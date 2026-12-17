module
public import Proofs.Galois.GaloisNumberFieldAlgHom34
public import Proofs.Measure.MeasureGaloisNumberField273
public import Proofs.Measure.MeasurableExpNnreal2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_1072 {g : aux_sym_6503} {Lp : ℕ} (t : AuxStruct14 g Lp) (σ : L ≃ₐ[ℚ] L) {n iA aux_sym_6470 : ℕ}
    (hK : g.K ≤ 2 * Lp) (h_step_26368 : Lp ≤ iA) (aux_sym_6565 : iA ≤ aux_sym_6470) (aux_sym_9582 : aux_sym_6470 ≤ g.K)
    (aux_sym_3753 : ∀ i, iA ≤ i → i < aux_sym_6470 → t.aux_sym_8806 i = 1) (aux_sym_6647 : ∀ i, aux_sym_6470 ≤ i → t.aux_sym_8806 i = 0)
    (hn : t.n ≤ n) (h1 : 1 ≤ n) :
    ∃ C : AuxNs423 g n (t.n + 1) 1 σ (Real.exp ((Lp : ℝ) * g.η)),
      ∀ τ', (C.S (t.n + 1) τ').f = (algHomDef_44 σ (g.aux_sym_4361 iA aux_sym_6470) (t.auxDef_13255 iA) τ').f := by
  classical
  have hft : ∀ i, t.aux_sym_8806 i ≤ t.n := fun i => t.anti (Nat.zero_le i)
  have hex : ∀ r : ℕ, ∃ i, t.aux_sym_8806 i ≤ r := fun r => ⟨g.K, by rw [t.zero g.K le_rfl]; exact Nat.zero_le r⟩
  choose h hspec aux_sym_2099 using fun r => (⟨Nat.find (hex r), Nat.find_spec (hex r),
    fun j hj => Nat.find_min (hex r) hj⟩ : ∃ m, t.aux_sym_8806 m ≤ r ∧ ∀ j < m, ¬ t.aux_sym_8806 j ≤ r)
  have hlt : ∀ r i, r < t.aux_sym_8806 i ↔ i < h r := by
    intro r i
    constructor
    · intro hi
      by_contra hc
      have h2 := t.anti (not_lt.mp hc)
      have h3 := hspec r
      omega
    · intro hi
      have := aux_sym_2099 r i hi
      omega
  have h_step_35783 : ∀ r, (if r < t.n then min (h r) iA - (h r - Lp) else aux_sym_6470 - iA) ≤ Lp := by
    intro r
    split_ifs <;> first | omega | simp_all
  refine ⟨⟨fun r τ' => ⟨fun _ => 1,
      fun i => (if τ' = 1 then (if t.n < r then (if iA ≤ i ∧ i < aux_sym_6470 then 1 else 0) else 0) else 0) +
        (if τ' = σ then (if i < iA then min (t.aux_sym_8806 i) r - min (t.aux_sym_8806 (i + Lp)) r else 0) else 0),
      fun _ => le_rfl, fun _ _ => rfl⟩,
    fun r => if r < t.n then h r - Lp else iA,
    fun r => if r < t.n then min (h r) iA - (h r - Lp) else aux_sym_6470 - iA,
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
    apply mul_le_mul_of_nonneg_right _ g.fld_2681.le
    exact_mod_cast h_step_35783 r
  · intro r hr i
    have a1 := hft i
    have a2 := hft (i + Lp)
    have a3 := t.anti (Nat.le_add_right i Lp)
    rcases Nat.lt_or_ge r t.n with hrn | hrn
    · have aux_sym_9320 : algHomDef_267 (t.n + 1) 1 σ r = σ := by
        rw [algHomDef_267, if_neg (by omega)]
      rw [aux_sym_9320]
      have e1 := hlt r i
      have e2 := hlt r (i + Lp)
      dsimp only
      by_cases a : i < h r <;> by_cases b : i + Lp < h r <;>
        simp only [a, b, iff_true, iff_false, not_lt] at e1 e2 <;> split_ifs <;> first | omega | simp_all
    · have hrN : r = t.n := by omega
      subst hrN
      have aux_sym_9320 : algHomDef_267 (t.n + 1) 1 σ t.n = 1 := by
        rw [algHomDef_267, if_pos rfl]
      rw [aux_sym_9320]
      dsimp only
      split_ifs <;> first | omega | simp_all
  · intro r hr τ' hτ
    funext i
    have a1 := hft i
    have a2 := hft (i + Lp)
    rcases Nat.lt_or_ge r t.n with hrn | hrn
    · have aux_sym_9320 : algHomDef_267 (t.n + 1) 1 σ r = σ := by
        rw [algHomDef_267, if_neg (by omega)]
      rw [aux_sym_9320] at hτ
      dsimp only
      split_ifs <;> first | omega | simp_all
    · have hrN : r = t.n := by omega
      subst hrN
      have aux_sym_9320 : algHomDef_267 (t.n + 1) 1 σ t.n = 1 := by
        rw [algHomDef_267, if_pos rfl]
      rw [aux_sym_9320] at hτ
      dsimp only
      split_ifs <;> first | omega | simp_all
  · intro τ'
    funext i
    have a1 := hft i
    have a2 := hft (i + Lp)
    simp only [algHomDef_44, aux_sym_6503.aux_sym_4361, AuxStruct14.auxDef_13255, AuxStruct14.aux_sym_8131]
    split_ifs <;> first | omega | simp_all

end aux_sym_9833.Field.AuxNs305
