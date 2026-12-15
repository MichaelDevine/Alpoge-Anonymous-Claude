module
public import Proofs.MatrixLinear.MatrixLinearNs1650PolynomialRingsIff
import Proofs.ConvexMeasure.ConvexMeasureNs432ConvexMeasureEq

@[expose] public section
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open MatrixLinearNs370
variable {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ × Bool → towerBound → ZMod (p ^ n)}

theorem core_arithmetic_eq_of_zmod_lem_28 {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) {k : τ → ℕ} (hk : ∀ α, k α ≤ n) : MatrixLinearNs1134 fun ω α => zmodZmodDef p (k α) (E α ω) := by
  let c := fun α => ZMod.castHom (pow_dvd_pow p (hk α)) (ZMod (p ^ k α))
  have := hE.comp (convex_measure_prop_of_surj_lem_8
    (AddMonoidHom.pi fun α => (c α).toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ : τ => ZMod (p ^ n)) α))
    (Function.Surjective.piMap fun α => ZMod.castHom_surjective (pow_dvd_pow p (hk α))))
  simp only [zmod_eq_lem_752 (hk _)]
  exact this

theorem core_arithmetic_eq_of_zmod_lem_226 (hE : MatrixLinearNs1134 fun ω α => E α ω) (β : σ) (y : ZMod (p ^ n)) :
    MatrixLinearNs1134 fun ω (_ : Unit) => (E (β, false) + y • E (β, true)) ω := by
  let ev := fun α => Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ n)) α
  refine hE.comp (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.pi fun _ : Unit => ev (β, false) + y • ev (β, true)) fun c => ?_)
  exact ⟨Pi.single (β, false) (c ()), funext fun _ => by simp [ev]⟩

theorem zmod_exists_lem_64 (hE : MatrixLinearNs1134 fun ω α => E α ω) (β : σ) : MatrixLinearNs1134 fun ω (_ : Unit) => E (β, true) ω :=
  hE.comp (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.pi fun _ : Unit => Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) (β, true))
    fun c => ⟨fun _ => c (), rfl⟩)

theorem disjoint_exists_lem_48 {j : σ → ℕ} (hj : ∀ β, j β < n) (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    ∃ (ι : σ → ℕ ↪ ℕ) (g : convexMeasureDef_312), (∀ β β' l l', ι β l = ι β' l' → β = β') ∧
      ∀ β b, convex_measure_eq_lem_1760 g (artinGaloisDef_50 (p ^ (j β + 1)) (ι β (Bool.toNat b))) = zmodZmodDef p (j β + 1) ∘ E (β, b) := by
  let c : σ ↪ ℕ := (Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding
  let ι : σ → ℕ ↪ ℕ := fun β => ⟨Nat.pair (c β), fun _ _ e => (Nat.pair_eq_pair.1 e).2⟩
  have sep : ∀ β β' l l', ι β l = ι β' l' → β = β' := fun _ _ _ _ e => c.injective (Nat.pair_eq_pair.1 e).1
  let idx : σ × Bool ↪ ℕ := ⟨fun α => ι α.1 α.2.toNat, fun α α' e => by
    obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.1 e
    exact Prod.ext (c.injective e₁) (by revert e₂; cases α.2 <;> cases α'.2 <;> simp)⟩
  have names := Heights.ConvexMeasureNs432.convex_measure_eq_lem_6372 (fun α : σ × Bool => p ^ (j α.1 + 1))
    (fun _ => Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt) idx
  have scheme_eq_lem_200 := core_arithmetic_eq_of_zmod_lem_28 hE (k := fun α => j α.1 + 1) fun α => hj α.1
  obtain ⟨g, hg⟩ := conj' names.1 scheme_eq_lem_200.1 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 names scheme_eq_lem_200)
  exact ⟨ι, g, sep, fun β b => funext fun ω => congrFun (congrFun hg ω) (β, b)⟩

omit [Fact p.Prime] in
theorem disjoint_eq_lem_44 {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') (q q' d d' : ℕ) :
    Disjoint (IsZmodLePred12 q ι d) (IsZmodLePred12 q' ι' d') := by
  refine Finset.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨l', -, e⟩ := Finset.mem_image.1 hx'
  exact h l l' (congrArg Prod.snd e).symm

variable {m : ℕ}
theorem zmod_eq_lem_702 {a : IsSubmoduleIffPred42 p m} {l : ℕ} (h : a l = 1) : IsPrimeIffPred22 a := by
  refine matrix_linear_iff_lem_298.2 fun e => (prime_zmod_iff_lem_2 (a l)).1 (h ▸ isUnit_one) ?_
  exact DFunLike.congr_fun e l

theorem core_arithmetic_eq_of_zmod_lem_22 (y : ZMod (p ^ (m + 1))) : IsPrimeIffPred22 (convexMeasureDef_40 0 + y • convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) :=
  zmod_eq_lem_702 (l := 0) (by simp)
theorem core_arithmetic_eq_lem_12442 : IsPrimeIffPred22 (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) := zmod_eq_lem_702 (l := 1) (by simp)

end PlacedTensorLiouville.MatrixLinearNs1650
