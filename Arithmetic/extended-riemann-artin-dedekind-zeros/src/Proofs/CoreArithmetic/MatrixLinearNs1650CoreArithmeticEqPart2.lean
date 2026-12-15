module
public import Proofs.MatrixLinear.MatrixLinearNs1650PolynomialRingsIffPart2
import Proofs.ConvexMeasure.ConvexMeasureNs432ConvexMeasureEqPart2

@[expose] public section
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open MatrixLinearNs370
variable {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
  {E : σ × Bool → towerBound → ZMod (p ^ n)}

theorem core_arithmetic_eq_of_zmod_lem_28 {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) {k : τ → ℕ} (hk : ∀ α, k α ≤ n) :
    MatrixLinearNs1134 fun ω α => zmodZmodDef p (k α) (E α ω) :=
  hE.comp <| convex_measure_prop_of_surj_lem_8 (AddMonoidHom.mk' (fun (x : τ → ZMod (p ^ n)) α => zmodZmodDef p (k α) (x α))
    fun _ _ => funext fun α => zmod_le_lem_42 (hk α) _ _) fun c => ⟨fun α => (c α).val, funext fun α => by
      simp [zmod_eq_lem_752 (hk α)]⟩

theorem core_arithmetic_eq_of_zmod_lem_226 (hE : MatrixLinearNs1134 fun ω α => E α ω) (β : σ) (y : ZMod (p ^ n)) :
    MatrixLinearNs1134 fun ω (_ : Unit) => (E (β, false) + y • E (β, true)) ω :=
  hE.comp <| convex_measure_prop_of_surj_lem_8 (AddMonoidHom.mk'
    (fun (x : σ × Bool → ZMod (p ^ n)) (_ : Unit) => x (β, false) + y • x (β, true))
    fun _ _ => funext fun _ => by simp only [Pi.add_apply, smul_add]; abel)
    fun c => ⟨Pi.single (β, false) (c ()), funext fun _ => by simp⟩

theorem zmod_exists_lem_64 (hE : MatrixLinearNs1134 fun ω α => E α ω) (β : σ) : MatrixLinearNs1134 fun ω (_ : Unit) => E (β, true) ω :=
  ((convex_measure_iff_lem_316.1 hE).1 (β, true)).comp (convex_measure_eq_lem_4216 (Equiv.funUnique Unit _).symm)

theorem disjoint_exists_lem_48 {j : σ → ℕ} (hj : ∀ β, j β < n) (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    ∃ (ι : σ → ℕ ↪ ℕ) (g : convexMeasureDef_312), (∀ β β' l l', ι β l = ι β' l' → β = β') ∧
      ∀ β b, convex_measure_eq_lem_1760 g (artinGaloisDef_50 (p ^ (j β + 1)) (ι β (Bool.toNat b))) = zmodZmodDef p (j β + 1) ∘ E (β, b) := by
  let c := Fintype.equivFin σ
  have hc : ∀ {β β'}, (c β : ℕ) = c β' → β = β' := fun h => c.injective (Fin.ext h)
  let ι : σ → ℕ ↪ ℕ := fun β => ⟨Nat.pair (c β), fun _ _ h => (Nat.pair_eq_pair.1 h).2⟩
  let idx : σ × Bool ↪ ℕ := ⟨fun α => ι α.1 α.2.toNat, fun ⟨_, b⟩ ⟨_, b'⟩ h => by
    obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 h; cases hc h₁; cases b <;> cases b' <;> simp_all⟩
  have names := Heights.ConvexMeasureNs432.convex_measure_eq_lem_6372 (fun α : σ × Bool => p ^ (j α.1 + 1))
    (fun _ => (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)) idx
  have scheme_eq_lem_200 := core_arithmetic_eq_of_zmod_lem_28 hE (k := fun α => j α.1 + 1) fun α => hj α.1
  obtain ⟨g, hg⟩ := conj' names.1 scheme_eq_lem_200.1 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 names scheme_eq_lem_200)
  exact ⟨ι, g, fun _ _ _ _ h => hc (Nat.pair_eq_pair.1 h).1,
    fun β b => funext fun ω => congrFun (congrFun hg ω) (β, b)⟩

omit [Fact p.Prime] in
theorem disjoint_eq_lem_44 {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') (q q' d d' : ℕ) :
    Disjoint (IsZmodLePred12 q ι d) (IsZmodLePred12 q' ι' d') :=
  Finset.disjoint_left.2 fun _ hx hx' => by
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨l', -, e⟩ := Finset.mem_image.1 hx'
    exact h l l' (congrArg Prod.snd e).symm

variable {m : ℕ}
theorem zmod_eq_lem_702 {a : IsSubmoduleIffPred42 p m} {l : ℕ} (h : a l = 1) : IsPrimeIffPred22 a :=
  matrix_linear_iff_lem_298.2 fun zero => by
    have := DFunLike.congr_fun zero l
    simp [zmodZmodDef_66, h, zmodZmodDef_58, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (Nat.one_lt_pow m.succ_ne_zero (Fact.out : p.Prime).one_lt)] at this

theorem core_arithmetic_eq_of_zmod_lem_22 (y : ZMod (p ^ (m + 1))) : IsPrimeIffPred22 (convexMeasureDef_40 0 + y • convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) :=
  zmod_eq_lem_702 (l := 0) (by simp [convexMeasureDef_40])

theorem core_arithmetic_eq_lem_12442 : IsPrimeIffPred22 (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) :=
  zmod_eq_lem_702 (l := 1) (by simp [convexMeasureDef_40])

end PlacedTensorLiouville.MatrixLinearNs1650
