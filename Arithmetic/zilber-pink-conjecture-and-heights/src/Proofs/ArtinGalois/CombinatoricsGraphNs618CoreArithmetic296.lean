module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1586
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure346

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem coreArithmeticDef_296 {g : CoreArithmeticNs2422} {Lp : ℕ} (t : TowerConstants g Lp) (σ : L ≃ₐ[ℚ] L) {n iA artinGaloisDef_970 : ℕ}
    (hK : g.K ≤ 2 * Lp) (h_eq_hyp_4546 : Lp ≤ iA) (core_arithmetic_le_of_exp_norm_lem : iA ≤ artinGaloisDef_970) (cardSumDef_10 : artinGaloisDef_970 ≤ g.K)
    (matrix_linear_le_lem_796 : ∀ i, iA ≤ i → i < artinGaloisDef_970 → t.scheme_eq_lem_284 i = 1) (witt_subspace_eq_zero_lem_174 : ∀ i, artinGaloisDef_970 ≤ i → t.scheme_eq_lem_284 i = 0)
    (hn : t.n ≤ n) (h1 : 1 ≤ n) :
    ∃ C : Chain2 g n (t.n + 1) 1 σ (Real.exp ((Lp : ℝ) * g.η)),
      ∀ τ', (C.S (t.n + 1) τ').f = (artinGaloisDef_316 σ (g.convexMeasureDef_346 iA artinGaloisDef_970) (t.convexMeasureDef_840 iA) τ').f := by
  classical
  have hft : ∀ i, t.scheme_eq_lem_284 i ≤ t.n := fun i => t.anti (Nat.zero_le i)
  have hex : ∀ r : ℕ, ∃ i, t.scheme_eq_lem_284 i ≤ r := fun r => ⟨g.K, by rw [t.zero g.K le_rfl]; exact Nat.zero_le r⟩
  choose h hspec artin_galois_exists_of_submodule_matrix_lem using fun r => (⟨Nat.find (hex r), Nat.find_spec (hex r),
    fun j hj => Nat.find_min (hex r) hj⟩ : ∃ m, t.scheme_eq_lem_284 m ≤ r ∧ ∀ j < m, ¬ t.scheme_eq_lem_284 j ≤ r)
  have hlt : ∀ r i, r < t.scheme_eq_lem_284 i ↔ i < h r := by
    intro r i
    constructor
    · intro hi
      by_contra hc
      have h2 := t.anti (not_lt.mp hc)
      have h3 := hspec r
      omega
    · intro hi
      have := artin_galois_exists_of_submodule_matrix_lem r i hi
      omega
  have h_le_hyp_10040 : ∀ r, (if r < t.n then min (h r) iA - (h r - Lp) else artinGaloisDef_970 - iA) ≤ Lp := by
    intro r
    split_ifs <;> first | omega | simp_all
  refine ⟨⟨fun r τ' => ⟨fun _ => 1,
      fun i => (if τ' = 1 then (if t.n < r then (if iA ≤ i ∧ i < artinGaloisDef_970 then 1 else 0) else 0) else 0) +
        (if τ' = σ then (if i < iA then min (t.scheme_eq_lem_284 i) r - min (t.scheme_eq_lem_284 (i + Lp)) r else 0) else 0),
      fun _ => le_rfl, fun _ _ => rfl⟩,
    fun r => if r < t.n then h r - Lp else iA,
    fun r => if r < t.n then min (h r) iA - (h r - Lp) else artinGaloisDef_970 - iA,
    fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r τ' i
    have a1 := hft i
    dsimp only
    split_ifs <;> first | omega | simp_all
  · intro τ' i
    dsimp only
    split_ifs <;> first | omega | simp_all
  · intro r _
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ g.val_fld_6058.le
    exact_mod_cast h_le_hyp_10040 r
  · intro r hr i
    have a1 := hft i
    have a2 := hft (i + Lp)
    have a3 := t.anti (Nat.le_add_right i Lp)
    rcases Nat.lt_or_ge r t.n with hrn | hrn
    · have val_fld_5684 : artinGaloisDef_1586 (t.n + 1) 1 σ r = σ := by
        rw [artinGaloisDef_1586, if_neg (by omega)]
      rw [val_fld_5684]
      have e1 := hlt r i
      have e2 := hlt r (i + Lp)
      dsimp only
      by_cases a : i < h r <;> by_cases b : i + Lp < h r <;>
        simp only [a, b, iff_true, iff_false, not_lt] at e1 e2 <;> split_ifs <;> first | omega | simp_all
    · have hrN : r = t.n := by omega
      subst hrN
      have val_fld_5684 : artinGaloisDef_1586 (t.n + 1) 1 σ t.n = 1 := by
        rw [artinGaloisDef_1586, if_pos rfl]
      rw [val_fld_5684]
      dsimp only
      split_ifs <;> first | omega | simp_all
  · intro r hr τ' hτ
    funext i
    have a1 := hft i
    have a2 := hft (i + Lp)
    rcases Nat.lt_or_ge r t.n with hrn | hrn
    · have val_fld_5684 : artinGaloisDef_1586 (t.n + 1) 1 σ r = σ := by
        rw [artinGaloisDef_1586, if_neg (by omega)]
      rw [val_fld_5684] at hτ
      dsimp only
      split_ifs <;> first | omega | simp_all
    · have hrN : r = t.n := by omega
      subst hrN
      have val_fld_5684 : artinGaloisDef_1586 (t.n + 1) 1 σ t.n = 1 := by
        rw [artinGaloisDef_1586, if_pos rfl]
      rw [val_fld_5684] at hτ
      dsimp only
      split_ifs <;> first | omega | simp_all
  · intro τ'
    funext i
    have a1 := hft i
    have a2 := hft (i + Lp)
    simp only [artinGaloisDef_316, CoreArithmeticNs2422.convexMeasureDef_346, TowerConstants.convexMeasureDef_840, TowerConstants.card_le_lem_910]
    split_ifs <;> first | omega | simp_all

end AnalyticZeroFree.Field.Quantitative
