import Target

private theorem orbit_isCycleOn {I : Type} (ρ : Equiv.Perm I) (a : I) :
    ρ.IsCycleOn {d | ρ.SameCycle a d} := by
  refine ⟨⟨?_, ρ.injective.injOn, ?_⟩, ?_⟩
  · intro d hd
    exact Equiv.Perm.sameCycle_apply_right.mpr hd
  · intro d hd
    refine ⟨ρ.symm d, ?_, ρ.apply_symm_apply d⟩
    apply Equiv.Perm.sameCycle_apply_right.mp
    change ρ.SameCycle a d at hd
    simpa only [ρ.apply_symm_apply] using hd
  · intro d hd e he
    exact (Equiv.Perm.SameCycle.symm hd).trans he

open Classical in
private theorem prefix_cycle {I : Type} [Fintype I] (ρ : Equiv.Perm I)
    (a : I) (w : I → ℤˣ)
    (h : ∏ e ∈ Finset.univ.filter (fun e => ρ.SameCycle a e), w e =
      (-1 : ℤˣ) ^ (Finset.univ.filter (fun e => ρ.SameCycle a e)).card) :
    ∃ c : {d // ρ.SameCycle a d} → ℤˣ,
      ∀ d : {d // ρ.SameCycle a d},
        c ⟨ρ d.val, Equiv.Perm.sameCycle_apply_right.mpr d.property⟩ =
          (-1) * w d.val * c d := by
  classical
  let orbit := Finset.univ.filter (fun e => ρ.SameCycle a e)
  have ha : a ∈ orbit := by simp [orbit, Equiv.Perm.SameCycle.refl]
  have hcycle : ρ.IsCycleOn (↑orbit : Set I) := by
    simpa [orbit] using orbit_isCycleOn ρ a
  have hrel (d : I) : d ∈ orbit ↔ ρ.SameCycle a d := by simp [orbit]
  let T := {d // ρ.SameCycle a d}
  let f (i : Fin orbit.card) : T :=
    ⟨(ρ ^ (i : ℕ)) a, Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl ρ a)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      apply Fin.ext
      exact hcycle.injOn_pow_apply ha i.isLt j.isLt (congrArg Subtype.val hij)
    · intro d
      obtain ⟨i, hi, hd⟩ := hcycle.exists_pow_eq ha ((hrel d.val).2 d.property)
      exact ⟨⟨i, hi⟩, Subtype.ext hd⟩
  let e := Equiv.ofBijective f hf
  let p (k : ℕ) : ℤˣ := ∏ j ∈ Finset.range k, (-1) * w ((ρ ^ j) a)
  have full : p orbit.card = 1 := by
    have hp : (∏ j ∈ Finset.range orbit.card, (-1 : ℤˣ) * w ((ρ ^ j) a)) =
        ∏ y ∈ orbit, (-1 : ℤˣ) * w y := by
      apply Finset.prod_bij (fun j _ => (ρ ^ j) a)
      · intro j _
        exact (hrel _).2 (Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl ρ a))
      · intro i hi j hj hij
        exact hcycle.injOn_pow_apply ha (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
      · intro y hy
        obtain ⟨j, hj, hjy⟩ := hcycle.exists_pow_eq ha hy
        exact ⟨j, Finset.mem_range.mpr hj, hjy⟩
      · intros
        rfl
    change p orbit.card = 1
    change (∏ j ∈ Finset.range orbit.card, (-1 : ℤˣ) * w ((ρ ^ j) a)) = 1
    rw [hp, Finset.prod_mul_distrib, Finset.prod_const]
    change ∏ y ∈ orbit, w y = _ at h
    rw [h, ← mul_pow]
    simp
  refine ⟨fun d => p (e.symm d).val, ?_⟩
  intro d
  obtain ⟨i, rfl⟩ := e.surjective d
  let next : T := ⟨ρ (e i).val, Equiv.Perm.sameCycle_apply_right.mpr (e i).property⟩
  change p (e.symm next).val = (-1) * w (e i).val * p (e.symm (e i)).val
  rw [e.symm_apply_apply]
  by_cases hi : i.val + 1 < orbit.card
  · have hn : e ⟨i.val + 1, hi⟩ = next := by
      apply Subtype.ext
      change (ρ ^ (i.val + 1)) a = ρ ((ρ ^ i.val) a)
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [← hn, e.symm_apply_apply]
    change p (i.val + 1) = (-1) * w ((ρ ^ i.val) a) * p i.val
    rw [show p (i.val + 1) = p i.val * ((-1) * w ((ρ ^ i.val) a)) from
      Finset.prod_range_succ _ _]
    ac_rfl
  · have hend : i.val + 1 = orbit.card := by have := i.isLt; omega
    have hz : 0 < orbit.card := Finset.card_pos.mpr ⟨a, ha⟩
    have hn : e ⟨0, hz⟩ = next := by
      apply Subtype.ext
      change (ρ ^ (0 : ℕ)) a = ρ ((ρ ^ i.val) a)
      rw [pow_zero, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← pow_succ', hend,
        hcycle.pow_card_apply ha]
    rw [← hn, e.symm_apply_apply]
    change p 0 = (-1) * w ((ρ ^ i.val) a) * p i.val
    rw [mul_comm, ← show p (i.val + 1) = p i.val * ((-1) * w ((ρ ^ i.val) a)) from
      Finset.prod_range_succ _ _, hend, full]
    simp [p]

open Classical in
private theorem cycle_signs {I : Type} [Fintype I] (ρ : Equiv.Perm I) (w : I → ℤˣ)
    (h : ∀ d : I, ∏ e ∈ Finset.univ.filter (fun e => ρ.SameCycle d e), w e =
      (-1 : ℤˣ) ^ (Finset.univ.filter (fun e => ρ.SameCycle d e)).card) :
    ∃ c : I → ℤˣ, ∀ d, c (ρ d) = (-1) * w d * c d := by
  classical
  let q (d : I) : Quotient (Equiv.Perm.SameCycle.setoid ρ) := Quotient.mk _ d
  let a (d : I) : I := Quotient.out (q d)
  have ha (d : I) : ρ.SameCycle (a d) d := Quotient.exact (Quotient.out_eq (q d))
  let g (b : I) := Classical.choose (prefix_cycle ρ b w (h b))
  let c (d : I) := g (a d) ⟨d, ha d⟩
  refine ⟨c, fun d => ?_⟩
  have hd : a (ρ d) = a d :=
    congrArg Quotient.out (Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr
      (Equiv.Perm.SameCycle.refl ρ d)))
  have hg := Classical.choose_spec (prefix_cycle ρ (a d) w (h (a d))) ⟨d, ha d⟩
  change g (a (ρ d)) ⟨ρ d, ha (ρ d)⟩ = _
  have transport (b b' : I) (he : b = b')
      (hb : ρ.SameCycle b (ρ d)) (hb' : ρ.SameCycle b' (ρ d)) :
      g b ⟨ρ d, hb⟩ = g b' ⟨ρ d, hb'⟩ := by
    subst b'
    rfl
  exact (transport _ _ hd _ _).trans hg

private theorem transversal_of_signs {I : Type} [Fintype I] [Nonempty I]
    (P : I → I → Option ℤˣ) (diag : ∀ d, P d d = some 1)
    (ρ : Equiv.Perm I) (w c : I → ℤˣ) (edge : ∀ d, P d (ρ d) = some (w d))
    (sign : ∀ d, c (ρ d) = (-1) * w d * c d) : SandwichTransversal P := by
  let n := Fintype.card I
  let _ : NeZero n := ⟨Fintype.card_ne_zero⟩
  let label : I ≃ ZMod n := (Fintype.equivFin I).trans (ZMod.finEquiv n).toEquiv
  let add (i d : I) := label.symm (label i + label d)
  let sub (j d : I) := label.symm (label j - label d)
  have hsub (i d) : sub (add i d) d = i := by simp [sub, add]
  have hadd (j d) : add (sub j d) d = j := by simp [sub, add]
  let X := I × ℤˣ × I
  let R : X ≃ X := {
    toFun := fun (i,t,d) => (i, c d * t, d)
    invFun := fun (i,g,d) => (i, (c d)⁻¹ * g, d)
    left_inv := by rintro ⟨i,t,d⟩; simp [← mul_assoc]
    right_inv := by rintro ⟨i,g,d⟩; simp [← mul_assoc]
  }
  let F : X ≃ X := {
    toFun := fun (i,t,d) => (i, t, if t = 1 then d else ρ d)
    invFun := fun (i,t,d) => (i, t, if t = 1 then d else ρ.symm d)
    left_inv := by rintro ⟨i,t,d⟩; by_cases h : t = 1 <;> simp [h]
    right_inv := by rintro ⟨i,t,d⟩; by_cases h : t = 1 <;> simp [h]
  }
  let C : X ≃ X := {
    toFun := fun (i,t,d) => (d, (-1) * c d * t, add i d)
    invFun := fun (d,g,j) => (sub j d, ((-1) * c d)⁻¹ * g, d)
    left_inv := by rintro ⟨i,t,d⟩; simp [hsub, ← mul_assoc]
    right_inv := by rintro ⟨d,g,j⟩; simp [hadd, ← mul_assoc]
  }
  let T : X ≃ X := {
    toFun := fun (i,t,d) => (i, (-1) * t, add i d)
    invFun := fun (i,g,j) => (i, (-1)⁻¹ * g, sub j i)
    left_inv := by
      rintro ⟨i,t,d⟩
      have hz : sub (add i d) i = d := by simpa [add, add_comm] using hsub d i
      simp [hz]
    right_inv := by
      rintro ⟨i,g,j⟩
      have hz : add i (sub j i) = j := by simpa [add, add_comm] using hadd j i
      simp [hz]
  }
  refine ⟨(R.symm.trans F).trans C, (R.symm.trans F).trans T, ?_⟩
  intro x
  obtain ⟨⟨i,t,d⟩, rfl⟩ := R.surjective x
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases Int.units_eq_one_or t with rfl | rfl
  · refine ⟨1, diag d, ?_⟩
    change (i, (-1 : ℤˣ) * 1, add i d) =
      (i, c d * 1 * 1 * ((-1) * c d * 1), add i d)
    rcases Int.units_eq_one_or (c d) with h | h <;> simp [h]
  · have hn : (-1 : ℤˣ) ≠ 1 := by decide
    refine ⟨w d, ?_, ?_⟩
    · change P d (if (-1 : ℤˣ) = 1 then d else ρ d) = some (w d)
      simpa [hn] using edge d
    · change (i, (-1 : ℤˣ) * (-1), add i (if (-1 : ℤˣ) = 1 then d else ρ d)) =
        (i, c d * (-1) * w d * ((-1) * c (if (-1 : ℤˣ) = 1 then d else ρ d) * (-1)),
          add i (if (-1 : ℤˣ) = 1 then d else ρ d))
      simp only [ite_eq_right hn, sign]
      rcases Int.units_eq_one_or (c d) with h | h <;>
        rcases Int.units_eq_one_or (w d) with hw | hw <;> simp [h, hw]

theorem wishpool_solution : wishpool_target_prop := by
  intro I _ _ P diag ρ w edge h
  obtain ⟨c, sign⟩ := cycle_signs ρ w h
  exact transversal_of_signs P diag ρ w c edge sign
