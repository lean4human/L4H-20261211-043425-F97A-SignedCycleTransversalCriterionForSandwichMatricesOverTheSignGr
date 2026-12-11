import Mathlib

/-- Transversal of a square sandwich matrix `P : I → I → G ∪ {0}` (`none` = `0`), note §2:
bijections `α` (multiplier) and `θ` (product) of the nonzero triples `I × G × I` with
`θ(i,g,d) = (i, g · p_{d,j} · h, e)` where `α(i,g,d) = (j,h,e)` and `p_{d,j} ≠ 0`. -/
def SandwichTransversal {I G : Type} [Mul G] (P : I → I → Option G) : Prop :=
  ∃ α θ : (I × G × I) ≃ (I × G × I), ∀ x : I × G × I,
    ∃ p : G, P x.2.2 (α x).1 = some p ∧ θ x = (x.1, x.2.1 * p * (α x).2.1, (α x).2.2)

open Classical in
/-- Lemma (signed-cycle transversal; Dong, Lemma 4.4), note §2: `P` has entries in
`{0, +1, -1}` (here `Option ℤˣ`), diagonal `1`; `ρ` permutes `I` with `p_{d,ρ d} = w_d ≠ 0`;
if on every cycle `C` of `ρ`, `∏_{d ∈ C} w_d = (-1)^{|C|}`, then `P` has a transversal
over `{+1,-1}`. -/
def wishpool_target_prop : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (P : I → I → Option ℤˣ),
    (∀ d, P d d = some 1) →
    ∀ (ρ : Equiv.Perm I) (w : I → ℤˣ), (∀ d, P d (ρ d) = some (w d)) →
      (∀ d : I, ∏ e ∈ Finset.univ.filter (fun e => ρ.SameCycle d e), w e =
          (-1 : ℤˣ) ^ (Finset.univ.filter (fun e => ρ.SameCycle d e)).card) →
      SandwichTransversal P
