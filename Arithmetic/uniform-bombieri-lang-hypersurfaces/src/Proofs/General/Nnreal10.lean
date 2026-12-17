import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 d n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem AuxNs97.AuxNs3819.nnreal_lem_60 (hR : AuxNs5326) {a : AuxNs97 K dep τ} (hK : K.AuxNs2514) (V : a.AuxNs3819)
    {g : aux_sym_4202} {z : ι → ℤ} {s t : aux_sym_788 dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : aux_sym_10349 (auxDef_1178 g a.F) (G.aux_sym_53 dep z a.F) K.π) :
    K.aux_sym_8586 (G.aux_sym_53 dep z a.F) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.aux_sym_5656 52) 90 1 := by
  have L := hR K hK (AuxStruct196 dep)
  have h₁ := L.mv a.F _ _ _ _ _ g a.aux_sym_662.1 (V.rep s t hst).2.1
  have h₂ := L.off _ _ _ _ _ 99 _ hoff h₁
  have h₃ := L.mono _ _ _ _ _ _ 90 _ 1 h₂ (hK.aux_le_lem_9100 (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₃

theorem AuxNs97.AuxNs3819.of_nnreal_lem_292 (hS : nnrealDef_225) {a : AuxNs97 K dep τ} (hK : K.AuxNs2514)
    (h_step_54327 : AuxNs38 K dep τ) (V : a.AuxNs3819) {g : aux_sym_4202} {z : ι → ℤ} {s t : aux_sym_788 dep → ℝ≥0} (l : ℤ)
    (hw : nnrealDef_157 s t)
    (h : K.aux_sym_8586 (G.aux_sym_53 dep z a.F) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.aux_sym_5656 52) 90 1) :
    a.AuxNs915 (aux_decl_657 A g ((V.x s t).step l)) (a.aux_sym_4865 z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK h_step_54327 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁

theorem aux_lem_20956 : auxDef_11218 := by
  intro _ hR hF hS hO A d n ι _ _ K dep τ a hK h_step_54327 V
  have aux_sym_864 : ∀ (g : aux_sym_4202) z s t (l : ℤ), nnrealDef_157 s t → aux_sym_10349 (auxDef_1178 g a.F) (G.aux_sym_53 dep z a.F) K.π →
      a.AuxNs915 (aux_decl_657 A g ((V.x s t).step l)) (a.aux_sym_4865 z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.AuxNs915 (aux_decl_657 A g ((V.x s t).step l)) (a.aux_sym_4865 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := V.nnreal_lem_60 hR hK hw.1 hoff
    refine ⟨V.of_nnreal_lem_292 hS hK h_step_54327 l hw hrp, fun hle => V.of_nnreal_lem_292 hS hK h_step_54327 l hw ?_⟩
    have h₀ := (hF K a.F z s t _ _ _ _ _ fun β => Or.inl (hle β)).1 hrp
    exact (hF K a.F 0 s t _ _ _ _ _ fun β => Or.inr rfl).2 h₀
  refine ⟨aux_sym_864, fun x hx => ⟨(aux_sym_864 (a.mv x.y) x.y x.s x.t _ hx.2 (a.fld_1858 x.y hx.1)).1, ?_⟩⟩
  have hrp := V.nnreal_lem_60 hR hK hx.2.1 (a.fld_1858 x.y hx.1)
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

end aux_sym_5167.E.AuxStruct286
