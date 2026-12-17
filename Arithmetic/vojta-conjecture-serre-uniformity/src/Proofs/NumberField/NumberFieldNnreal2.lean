import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 nnrealDef_157)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

variable {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem nnreal_lem_65 (hR : AuxNs5326) (hF : AuxNs4971) {a : AuxNs97 K dep τ} (hK : K.AuxNs2514)
    (V : a.AuxNs3819) {g : aux_sym_4202} {z : ι → K.C → ℤ} {s t : aux_sym_788 dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : aux_sym_10349 (auxDef_1178 g a.F) (aux_sym_387 (auxDef_1630 K dep z) a.F) K.π) :
    K.aux_sym_8586 a.F (auxDef_5215 K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.aux_sym_5656 52)
      90 1 := by
  obtain ⟨h₀, -, -, aux_sym_3375, -⟩ := (hF K).2 dep z 0
  rw [h₀, zero_add] at aux_sym_3375
  have h_step_18213 : aux_sym_10349 (auxDef_1178 g a.F) (aux_sym_387 (auxDef_1630 K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have h₁ := (hR K hK a.F (K.aux_sym_6674 (AuxStruct196 dep))).carry a.F (auxDef_1630 K dep z) (auxDef_5215 K dep z) g
    (G.wt dep s t) (V.x s t) (K.aux_sym_5656 60) 99 1 1 a.aux_sym_662.1 h_step_18213 aux_sym_3375 (V.rep s t hst).2.1
  have h₂ := (hR K hK a.F (auxDef_5215 K dep z)).mono _ _ _ _ _ 90 _ 1 h₁
    (hK.aux_le_lem_9100 (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₂

private theorem of_nnreal_lem_292 (hS : nnrealDef_225) {a : AuxNs97 K dep τ} (hK : K.AuxNs2514)
    (h_step_54327 : AuxNs38 K dep τ) (V : a.AuxNs3819) {g : aux_sym_4202} {z : ι → K.C → ℤ} {s t : aux_sym_788 dep → ℝ≥0} (l : ℤ)
    (hw : nnrealDef_157 s t)
    (h : K.aux_sym_8586 a.F (auxDef_5215 K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t)
      ((1 : ℕ) * K.aux_sym_5656 52) 90 1) :
    a.AuxNs915 (A.aux_decl_657 g ((V.x s t).step l)) (aux_sym_4865 K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK h_step_54327 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁

theorem aux_lem_20956 : auxDef_11218 := by
  intro hR hF hP hS hO A n ι _ _ K dep τ a hK h_step_54327 V
  have aux_sym_864 : ∀ (g : aux_sym_4202) z s t (l : ℤ), nnrealDef_157 s t →
      aux_sym_10349 (auxDef_1178 g a.F) (aux_sym_387 (auxDef_1630 K dep z) a.F) K.π →
      a.AuxNs915 (A.aux_decl_657 g ((V.x s t).step l)) (aux_sym_4865 K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.AuxNs915 (A.aux_decl_657 g ((V.x s t).step l)) (aux_sym_4865 K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := nnreal_lem_65 hR hF hK V hw.1 hoff
    refine ⟨of_nnreal_lem_292 hS hK h_step_54327 V l hw hrp, fun hle => of_nnreal_lem_292 hS hK h_step_54327 V l hw ?_⟩
    exact hP K hK a.F z 0 s t _ _ _ _ _ (fun β => Or.inl (hle β)) hrp
  have hadm : ∀ x, a.AuxNs149 x → expDef_79 K a.q a.aux_sym_9930 2 x.y := fun x hx l I =>
    (hx.1 l I).trans (by gcongr; norm_num)
  refine ⟨aux_sym_864, fun x hx => ⟨(aux_sym_864 (a.mv x.y) x.y x.s x.t _ hx.2 (a.fld_1858 x.y (hadm x hx))).1,
    ?_⟩⟩
  have hrp := nnreal_lem_65 hR hF hK V hx.2.1 (a.fld_1858 x.y (hadm x hx))
  have h_step_3053 := V.aux_sym_3054 x.s x.t x.β
  have hb : |((V.aux_sym_5807 x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.sig| ≤ 2 * K.aux_sym_5656 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [h_step_3053.1, h_step_3053.2]
  have h₁ := hS a hK h_step_54327 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2 hrp hb
  have e : 2 * (2 * K.aux_sym_5656 4) / K.lam = 4 / (K.Q : ℝ) ^ 4 := by
    rw [aux_sym_190.AuxNs2514.aux_eq_lem_12762]
    field_simp [hK.aux_sym_9855.ne', (hK.aux_lt_lem_883 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.aux_lt_lem_883 4) (hK.aux_le_lem_42 (by norm_num))
  have hle : 1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.aux_sym_5656 4) / K.lam ≤ 5 / (K.Q : ℝ) ^ 4 := by
    rw [e]
    have : 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 := by ring
    linarith
  exact (hO a hK h_step_54327 _ (V.val x) _ (V.aux_sym_3124 x) _ _ _ _ h₁).1 hle le_rfl

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
