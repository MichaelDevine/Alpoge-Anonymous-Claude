module

public import Proofs.Galois.GaloisNumberFieldDist10
public import Proofs.Ideal.IdealFilterContinuousLe
public import Proofs.Galois.GaloisNumberFieldNnrealEq3
public import Proofs.Measure.MeasureGaloisNumberField131
public import Proofs.Measure.MeasureIntegrableGaloisEq
public import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

namespace GaloisNumberFieldNs58

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_eq_lem_61 (h : Ext L) (g : aux_sym_4202 aux_sym_247) (a b : h.W.M.F) : dist (g • a) (g • b) = dist a b :=
  (h.W.aux_lem_11934 g).dist_eq a b

theorem aux_eq_lem_6174 (h : Ext L) (g : aux_sym_4202 aux_sym_247) (a : h.W.M.F) : aux_sym_2804 (g • a) = aux_sym_2804 a := by
  show dist (g • a) 0 = dist a 0
  rw [← dist_eq_lem_61 h g a 0]
  congr 1
  exact (h.W.aux_sym_4690 g).symm

theorem aux_eq_lem_2863 (h : Ext L) (g : aux_sym_4202 aux_sym_247) (a : h.W.M.F) : (g • a).aux_sym_181 = a.aux_sym_181 := by
  rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_14757]

theorem eq_of_nnreal_lem_373 (h : Ext L) (g : aux_sym_4202 aux_sym_247) (c : ℝ≥0) (a : h.W.M.F) : g • (c • a) = c • (g • a) := by
  rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.eq_of_nnreal_lem_290, ← AuxStruct53.aux_eq_lem_22]

theorem eq_of_nnreal_lem_258 (h : Ext L) (g : aux_sym_4202 aux_sym_247) (c : ℝ≥0) (a b : h.W.M.F) :
    g • (c • (a ⊞₂ b)) = c • (g • a ⊞₂ g • b) := by
  simp only [AuxStruct53.aux_eq_lem_22, AuxStruct53.eq_of_nnreal_lem_290, AuxStruct53.aux_eq_lem_10995]

theorem of_nnreal_finset_lem_7 (h : Ext L) {I : Finset aux_sym_247} {a : h.W.M.F} (ha : AuxNs6681 I a) (c : ℝ≥0) :
    AuxNs6681 I (c • a) := fun g I' hg hd => by
  rw [eq_of_nnreal_lem_373 h g c a, ha g I' hg hd]

theorem of_finset_lem_323 (h : Ext L) {I : Finset aux_sym_247} {a b : h.W.M.F} (ha : AuxNs6681 I a) (hb : AuxNs6681 I b) :
    AuxNs6681 I (a ⊞₂ b) := fun g I' hg hd => by
  have e1 : g • a = a := ha g I' hg hd
  have e2 : g • b = b := hb g I' hg hd
  rw [AuxStruct53.aux_eq_lem_22] at e1 e2 ⊢
  rw [AuxStruct53.aux_eq_lem_10995, e1, e2]

theorem finset_mem_lem_15 (h : Ext L) : ∀ l : List h.W.M.F, (∀ x ∈ l, ∃ I : Finset aux_sym_247, AuxNs6681 I x) →
    ∃ J₀ : Finset aux_sym_247, ∀ x ∈ l, AuxNs6681 J₀ x
  | [], _ => ⟨∅, by simp⟩
  | a :: l, hl => by
    obtain ⟨Ia, ha⟩ := hl a (by simp)
    obtain ⟨J₀, hJ₀⟩ := finset_mem_lem_15 h l fun x hx => hl x (by simp [hx])
    refine ⟨Ia ∪ J₀, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha.mono (by intro n hn; simp [hn])
    · exact (hJ₀ x hx).mono (by intro n hn; simp [hn])

theorem aux_lem_27649 (h : Ext L) : auxDef_1821 (0 : h.W.M.F) := by
  show (0 : h.W.M.F).aux_sym_181 = 0
  rw [← aux_sym_10020.nnreal_eq_zero_lem_2 (0 : h.W.M.F), aux_sym_6440.aux_sym_1080]
  simp

theorem le_of_dist_nnreal_lem_9 {h : AuxStruct6 L} {p : aux_sym_360 L} {n : (h.aux_sym_7739 p).T.toAuxStruct262.X} (hn : n ∈ auxDef_11215 (h.aux_sym_7739 p))
    {Y Y₀ U₂ U₀ W₂ w : h.W.M.F} {A : ℝ≥0} {θ ρ : ℝ}
    (hY : auxDef_1821 Y) (h_step_50514 : auxDef_1821 Y₀) (hU₂ : auxDef_1821 U₂) (hU₀ : auxDef_1821 U₀) (hW₂ : auxDef_1821 W₂)
    (hw : auxDef_1821 w) (h_step_49554 : dist Y Y₀ ≤ θ) (hdU : dist U₂ U₀ ≤ θ) (h_step_9116 : dist (A • W₂) (A • w) ≤ θ)
    (h_step_48380 : aux_sym_2804 W₂ ≤ ρ) (h_step_8807 : aux_sym_2804 Y₀ ≤ ρ) (hθ : 0 ≤ θ) (hA : 1 ≤ (A : ℝ)) :
    |(h.aux_sym_7739 p).aux_sym_195.b Y (aux_sym_7026 (h.aux_sym_7739 p) n (A • (U₂ ⊞₂ W₂))) -
        (h.aux_sym_7739 p).aux_sym_195.b Y (aux_sym_7026 (h.aux_sym_7739 p) n (A • U₂))| ≤
      |(h.aux_sym_7739 p).aux_sym_195.b Y₀ (aux_sym_7026 (h.aux_sym_7739 p) n (A • (U₀ ⊞₂ w))) -
        (h.aux_sym_7739 p).aux_sym_195.b Y₀ (aux_sym_7026 (h.aux_sym_7739 p) n (A • U₀))| + 4 * A * θ * ρ := by
  have hρ : 0 ≤ ρ := (aux_sym_10020.aux_sym_6881 _).trans h_step_8807
  have cs : ∀ a : h.W.M.F, auxDef_1821 a → auxDef_1821 (A • a) := fun a ha => by
    have e : a.aux_sym_181 = 0 := ha
    show (A • a).aux_sym_181 = 0
    rw [aux_sym_6440.aux_sym_1080, e, mul_zero]
  have aux_sym_3044 : ∀ a b : h.W.M.F, auxDef_1821 a → auxDef_1821 b → auxDef_1821 (a ⊞₂ b) := fun a b ha hb => by
    have e : a.aux_sym_181 = 0 := ha
    have e' : b.aux_sym_181 = 0 := hb
    show (a ⊞₂ b).aux_sym_181 = 0
    rw [aux_sym_6440.aux_eq_lem_2289, e, e', add_zero]
  have hm : ∀ z : h.W.M.F, auxDef_1821 z → aux_sym_7026 (h.aux_sym_7739 p) n z ∈ auxDef_1845 (h.aux_sym_7739 p) :=
    fun z hz => (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).fld_336 n hn z hz
  have aux_sym_5336 := cs _ (aux_sym_3044 _ _ hU₂ hW₂)
  have aux_sym_5555 := cs _ hU₂
  have k1' := cs _ (aux_sym_3044 _ _ hU₀ hw)
  have aux_sym_1630 := cs _ hU₀
  have aux_sym_10280 := dist_le_lem_305 (hm _ aux_sym_5336) (hm _ aux_sym_5555) hY h_step_50514
  have E2 := dist_le_lem_305 (hm _ aux_sym_5336) (hm _ k1') h_step_50514 (aux_lem_27649 h.toExt)
  have aux_sym_2639 := dist_le_lem_305 (hm _ aux_sym_5555) (hm _ aux_sym_1630) h_step_50514 (aux_lem_27649 h.toExt)
  have aux_sym_10725 := aux_eq_zero_lem_133 (hm _ aux_sym_5336)
  have h_step_32182 := aux_eq_zero_lem_133 (hm _ k1')
  have aux_sym_8426 := aux_eq_zero_lem_133 (hm _ aux_sym_5555)
  have h_step_18342 := aux_eq_zero_lem_133 (hm _ aux_sym_1630)
  have aux_sym_8050 : dist (aux_sym_7026 (h.aux_sym_7739 p) n (A • (U₂ ⊞₂ W₂))) (aux_sym_7026 (h.aux_sym_7739 p) n (A • U₂)) ≤ A * ρ := by
    refine (dist_le_lem_166 hn aux_sym_5336 aux_sym_5555).trans ?_
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm, aux_sym_10020.dist_eq_lem_127]
    exact mul_le_mul_of_nonneg_left h_step_48380 (NNReal.coe_nonneg A)
  have h_step_52523 : dist (aux_sym_7026 (h.aux_sym_7739 p) n (A • (U₂ ⊞₂ W₂))) (aux_sym_7026 (h.aux_sym_7739 p) n (A • (U₀ ⊞₂ w))) ≤
      A * θ + θ := by
    refine (dist_le_lem_166 hn aux_sym_5336 k1').trans ?_
    rw [aux_sym_10020.aux_sym_7451, aux_sym_10020.aux_sym_7451]
    refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
    rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    have := mul_le_mul_of_nonneg_left hdU (NNReal.coe_nonneg A)
    linarith
  have h_step_44167 : dist (aux_sym_7026 (h.aux_sym_7739 p) n (A • U₂)) (aux_sym_7026 (h.aux_sym_7739 p) n (A • U₀)) ≤ A * θ := by
    refine (dist_le_lem_166 hn aux_sym_5555 aux_sym_1630).trans ?_
    rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    exact mul_le_mul_of_nonneg_left hdU (NNReal.coe_nonneg A)
  have h_step_4779 : dist Y₀ 0 ≤ ρ := h_step_8807
  have aux_sym_918 := mul_le_mul h_step_49554 aux_sym_8050 dist_nonneg hθ
  have aux_sym_3199 := mul_le_mul h_step_4779 h_step_52523 dist_nonneg hρ
  have aux_sym_7320 := mul_le_mul h_step_4779 h_step_44167 dist_nonneg hρ
  have aux_sym_4884 : θ * ρ ≤ A * (θ * ρ) := le_mul_of_one_le_left (mul_nonneg hθ hρ) hA
  have L1 := le_abs_self ((h.aux_sym_7739 p).aux_sym_195.b Y₀ (aux_sym_7026 (h.aux_sym_7739 p) n (A • (U₀ ⊞₂ w))) -
    (h.aux_sym_7739 p).aux_sym_195.b Y₀ (aux_sym_7026 (h.aux_sym_7739 p) n (A • U₀)))
  have L2 := neg_abs_le ((h.aux_sym_7739 p).aux_sym_195.b Y₀ (aux_sym_7026 (h.aux_sym_7739 p) n (A • (U₀ ⊞₂ w))) -
    (h.aux_sym_7739 p).aux_sym_195.b Y₀ (aux_sym_7026 (h.aux_sym_7739 p) n (A • U₀)))
  rw [abs_le] at aux_sym_10280 E2 aux_sym_2639 ⊢
  constructor <;>
    linarith [aux_sym_10280.1, aux_sym_10280.2, E2.1, E2.2, aux_sym_2639.1, aux_sym_2639.2, aux_sym_918, aux_sym_3199, aux_sym_7320, aux_sym_4884, aux_sym_10725, h_step_32182, aux_sym_8426, h_step_18342, L1, L2]

end GaloisNumberFieldNs58

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {p : aux_sym_360 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace AuxStruct10

theorem aux_sym_4038 (U : AuxStruct10 h p ℓ A ρ o) {γ : ℝ}
    (hγ : U.r * √(2 * (U.e + U.κ)) + U.ε + A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ aux_decl_482 h.toExt ℓ o → ∀ z w : h.W.M.F, aux_sym_270 h.toExt ρ z →
      aux_sym_270 h.toExt ρ w → AuxNs2807 h.toExt {y, u} {z, w} →
        |U.s.auxDef_274.b y (U.s.auxDef_274.aux_sym_344 (A • (u ⊞₂ w))) - U.s.auxDef_274.b y (U.s.auxDef_274.aux_sym_344 (A • u))| ≤ A * γ := by
  intro y u h_step_241 z w _ hw hap
  simp only [aux_decl_482, Set.mem_setOf_eq] at h_step_241
  obtain ⟨hy0, hu0, i, g, hdy, hdu⟩ := h_step_241
  obtain ⟨hw0, h_step_23058⟩ := hw
  obtain ⟨k, I, J, h_step_6299, -, hA, hB⟩ := aux_lem_31689 h.toExt hap g⁻¹ U.I₀
  obtain ⟨h_step_1474, hyI⟩ := hA y (Set.mem_insert _ _)
  obtain ⟨hku, h_step_31596⟩ := hA u (Set.mem_insert_of_mem _ (Set.mem_singleton u))
  have h_step_54908 : AuxNs6681 J (k • w) := hB w (Set.mem_insert_of_mem _ (Set.mem_singleton w))
  obtain ⟨J₀, hJ₀⟩ := GaloisNumberFieldNs58.finset_mem_lem_15 h.toExt U.s.aux_sym_9445 fun x hx =>
    let ⟨I', _, hI'⟩ := U.s.aux_sym_3399 x hx; ⟨I', hI'⟩
  obtain ⟨σ, h_step_44857, h_step_37952, aux_sym_2506, h_step_54295, -, h_step_21542⟩ := finset_eq_lem_78 U.s J₀ hJ₀ h_step_6299.symm
  obtain ⟨g₀, hg₀⟩ := (auxDef_8594 h.toExt).spec (I ∪ J ∪ U.I₀)
  have hK1 : I ⊆ I ∪ J ∪ U.I₀ := by intro n hn; simp [hn]
  have hK2 : J ⊆ I ∪ J ∪ U.I₀ := by intro n hn; simp [hn]
  have h_step_2971 : U.I₀ ⊆ I ∪ J ∪ U.I₀ := by intro n hn; simp [hn]
  have aux_sym_1371 : (auxDef_8594 h.toExt).φ (k • y) = g₀ • k • y := hg₀ _ (hyI.mono hK1)
  have aux_sym_1945 : (auxDef_8594 h.toExt).φ (k • u) = g₀ • k • u := hg₀ _ (h_step_31596.mono hK1)
  have aux_sym_4323 : (auxDef_8594 h.toExt).φ (k • w) = g₀ • k • w := hg₀ _ (h_step_54908.mono hK2)
  have c1 : (auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1 = g₀ • (U.aux_sym_3989 i).1 := hg₀ _ ((U.aux_sym_1635 i).1.mono h_step_2971)
  have c2 : (auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).2 = g₀ • (U.aux_sym_3989 i).2 := hg₀ _ ((U.aux_sym_1635 i).2.mono h_step_2971)
  have h_step_1371 : (auxDef_8594 h.toExt).φ (A • (k • u ⊞₂ k • w)) =
      A • ((auxDef_8594 h.toExt).φ (k • u) ⊞₂ (auxDef_8594 h.toExt).φ (k • w)) := by
    rw [hg₀ _ (GaloisNumberFieldNs58.of_nnreal_finset_lem_7 h.toExt
      (GaloisNumberFieldNs58.of_finset_lem_323 h.toExt (h_step_31596.mono hK1) (h_step_54908.mono hK2)) A), aux_sym_1945, aux_sym_4323,
      GaloisNumberFieldNs58.eq_of_nnreal_lem_258 h.toExt]
  have h_step_8936 : (auxDef_8594 h.toExt).φ (A • (k • u)) = A • (auxDef_8594 h.toExt).φ (k • u) := by
    rw [hg₀ _ (GaloisNumberFieldNs58.of_nnreal_finset_lem_7 h.toExt (h_step_31596.mono hK1) A), aux_sym_1945, GaloisNumberFieldNs58.eq_of_nnreal_lem_373 h.toExt]
  have aux_sym_4598 : σ • (auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1 = (auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1 := h_step_37952 _ (U.aux_sym_1635 i).1
  have fU : σ • (auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).2 = (auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).2 := h_step_37952 _ (U.aux_sym_1635 i).2
  have eg : ∀ a b : h.W.M.F, dist (g⁻¹ • a) b = dist a (g • b) := fun a b => by
    rw [← GaloisNumberFieldNs58.dist_eq_lem_61 h.toExt g (g⁻¹ • a) b, smul_inv_smul]
  have aux_sym_5730 : dist (σ • (auxDef_8594 h.toExt).φ (k • y)) ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1) ≤ U.θ := by
    rw [← aux_sym_4598, GaloisNumberFieldNs58.dist_eq_lem_61 h.toExt, aux_sym_1371, c1, GaloisNumberFieldNs58.dist_eq_lem_61 h.toExt, h_step_1474]
    have t1 := dist_triangle (g⁻¹ • y) (ℓ i).1 (U.aux_sym_3989 i).1
    have aux_sym_9222 : dist (g⁻¹ • y) (ℓ i).1 ≤ o := by rw [eg]; exact hdy
    linarith [(U.aux_sym_3679 i).1, dist_comm (U.aux_sym_3989 i).1 (ℓ i).1]
  have aux_sym_1596 : dist (σ • (auxDef_8594 h.toExt).φ (k • u)) ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).2) ≤ U.θ := by
    rw [← fU, GaloisNumberFieldNs58.dist_eq_lem_61 h.toExt, aux_sym_1945, c2, GaloisNumberFieldNs58.dist_eq_lem_61 h.toExt, hku]
    have t1 := dist_triangle (g⁻¹ • u) (ℓ i).2 (U.aux_sym_3989 i).2
    have aux_sym_9222 : dist (g⁻¹ • u) (ℓ i).2 ≤ o := by rw [eg]; exact hdu
    linarith [(U.aux_sym_3679 i).2, dist_comm (U.aux_sym_3989 i).2 (ℓ i).2]
  have aux_sym_1612 : auxDef_1821 (σ • (auxDef_8594 h.toExt).φ (k • y)) := by
    show (σ • (auxDef_8594 h.toExt).φ (k • y)).aux_sym_181 = 0
    rw [aux_sym_1371, GaloisNumberFieldNs58.aux_eq_lem_2863 h.toExt, GaloisNumberFieldNs58.aux_eq_lem_2863 h.toExt, GaloisNumberFieldNs58.aux_eq_lem_2863 h.toExt]
    exact hy0
  have mU : auxDef_1821 (σ • (auxDef_8594 h.toExt).φ (k • u)) := by
    show (σ • (auxDef_8594 h.toExt).φ (k • u)).aux_sym_181 = 0
    rw [aux_sym_1945, GaloisNumberFieldNs58.aux_eq_lem_2863 h.toExt, GaloisNumberFieldNs58.aux_eq_lem_2863 h.toExt, GaloisNumberFieldNs58.aux_eq_lem_2863 h.toExt]
    exact hu0
  have aux_sym_5687 : auxDef_1821 (σ • (auxDef_8594 h.toExt).φ (k • w)) := by
    show (σ • (auxDef_8594 h.toExt).φ (k • w)).aux_sym_181 = 0
    rw [aux_sym_4323, GaloisNumberFieldNs58.aux_eq_lem_2863 h.toExt, GaloisNumberFieldNs58.aux_eq_lem_2863 h.toExt, GaloisNumberFieldNs58.aux_eq_lem_2863 h.toExt]
    exact hw0
  have h_step_48380 : aux_sym_2804 (σ • (auxDef_8594 h.toExt).φ (k • w)) = aux_sym_2804 w := by
    rw [aux_sym_4323, GaloisNumberFieldNs58.aux_eq_lem_6174 h.toExt, GaloisNumberFieldNs58.aux_eq_lem_6174 h.toExt, GaloisNumberFieldNs58.aux_eq_lem_6174 h.toExt]
  have h_step_8807 : aux_sym_2804 ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1) ≤ ρ := by
    rw [c1, GaloisNumberFieldNs58.aux_eq_lem_6174 h.toExt]; exact (U.norm_le i).1
  have hρ : 0 ≤ ρ := (aux_sym_10020.aux_sym_6881 _).trans (U.norm_le i).1
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast U.aux_sym_10029
  have h_step_37854 : A ≠ 0 := fun h0 => by
    have := U.aux_sym_10029
    rw [h0] at this
    exact absurd this (by norm_num)
  have h_step_43276 : (A : ℝ) ≠ 0 := (lt_of_lt_of_le one_pos hA1).ne'
  obtain ⟨h_step_22339, -⟩ := U.aux_sym_5172
  have h_step_50514 : auxDef_1821 ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1) := (h_step_22339 _ (U.mem i).1).1
  have hU₀ : auxDef_1821 ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).2) := by
    have e1 : (A • (auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).2).aux_sym_181 = 0 := (h_step_22339 _ (U.mem i).2.1).1
    rw [aux_sym_6440.aux_sym_1080] at e1
    exact (mul_eq_zero.1 e1).resolve_left h_step_43276
  have h_step_44149 : (A • σ • (auxDef_8594 h.toExt).φ (k • w)).aux_sym_181 = 0 := by
    have e : (σ • (auxDef_8594 h.toExt).φ (k • w)).aux_sym_181 = 0 := aux_sym_5687
    rw [aux_sym_6440.aux_sym_1080, e, mul_zero]
  obtain ⟨h_step_48239, aux_sym_1439, hzb, hzJ, h_step_24935⟩ :=
    aux_lem_29105 h.toExt h_step_44149 (GaloisNumberFieldNs58.of_nnreal_finset_lem_7 h.toExt (h_step_21542 _ h_step_54908) A) U.fld_2680
  have h_step_15700 : A • (A⁻¹ • h_step_48239) = h_step_48239 := by rw [smul_smul, mul_inv_cancel₀ h_step_37854, one_smul]
  have hwc : auxDef_1821 (A⁻¹ • h_step_48239) := by
    have e : h_step_48239.aux_sym_181 = 0 := aux_sym_1439
    show (A⁻¹ • h_step_48239).aux_sym_181 = 0
    rw [aux_sym_6440.aux_sym_1080, e, mul_zero]
  have h_step_12497 : A • (A⁻¹ • h_step_48239) ∈ finsetDef_49 h.toExt U.r' := by
    rw [h_step_15700]
    simp only [finsetDef_49, Set.mem_setOf_eq]
    refine ⟨aux_sym_1439, hzb, ?_, aux_sym_2506, h_step_54295, hzJ⟩
    have t1 : aux_sym_2804 h_step_48239 ≤ dist h_step_48239 (A • σ • (auxDef_8594 h.toExt).φ (k • w)) +
        aux_sym_2804 (A • σ • (auxDef_8594 h.toExt).φ (k • w)) := dist_triangle h_step_48239 (A • σ • (auxDef_8594 h.toExt).φ (k • w)) 0
    rw [aux_sym_10020.aux_eq_lem_14871, h_step_48380, dist_comm] at t1
    have t2 := mul_le_mul_of_nonneg_left h_step_23058 (NNReal.coe_nonneg A)
    have aux_sym_9222 := U.aux_sym_4136
    have aux_sym_8421 : U.θ ≤ A * U.θ := le_mul_of_one_le_left U.fld_2680.le hA1
    linarith
  have hst := AuxNs6320.AuxNs99.aux_sym_4038 (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)) U.s.aux_lem_10371 U.aux_sym_940 U.aux_sym_5172 U.adm
    (U.mem i).2.2.1 hU₀ hwc h_step_12497 U.fld_2906
  have hg : ∀ (Y : h.W.M.F) (m m' : (h.aux_sym_7739 p).T.toAuxStruct262.X),
      (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_5421 U.s.aux_sym_283 Y m - (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_5421 U.s.aux_sym_283 Y m' =
        (h.aux_sym_7739 p).aux_sym_195.b Y m - (h.aux_sym_7739 p).aux_sym_195.b Y m' := fun Y m m' => by
    show (h.aux_sym_7739 p).aux_sym_195.b Y m - (h.aux_sym_7739 p).aux_sym_195.b Y U.s.aux_sym_283 -
      ((h.aux_sym_7739 p).aux_sym_195.b Y m' - (h.aux_sym_7739 p).aux_sym_195.b Y U.s.aux_sym_283) = _
    ring
  have hst' : |(h.aux_sym_7739 p).aux_sym_195.b ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1)
        (aux_sym_7026 (h.aux_sym_7739 p) U.s.aux_sym_283 (A • ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).2 ⊞₂ A⁻¹ • h_step_48239))) -
      (h.aux_sym_7739 p).aux_sym_195.b ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1)
        (aux_sym_7026 (h.aux_sym_7739 p) U.s.aux_sym_283 (A • (auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).2))| ≤ U.r * √(2 * (U.e + U.κ)) + U.ε := by
    rw [← hg]; exact hst
  have h_step_9116 : dist (A • σ • (auxDef_8594 h.toExt).φ (k • w)) (A • (A⁻¹ • h_step_48239)) ≤ U.θ := by rw [h_step_15700]; exact h_step_24935
  have h_step_38839 : aux_sym_2804 (σ • (auxDef_8594 h.toExt).φ (k • w)) ≤ ρ := by rw [h_step_48380]; exact h_step_23058
  have h_step_42453 := GaloisNumberFieldNs58.le_of_dist_nnreal_lem_9 U.s.aux_lem_10371 aux_sym_1612 h_step_50514 mU hU₀ aux_sym_5687 hwc aux_sym_5730 aux_sym_1596 h_step_9116 h_step_38839 h_step_8807 U.fld_2680.le hA1
  have h_step_45986 : ∀ Z : h.W.M.F, (h.aux_sym_2198 p).aux_decl_812 σ (aux_sym_7026 (h.aux_sym_7739 p) U.s.aux_sym_283 Z) = aux_sym_7026 (h.aux_sym_7739 p) U.s.aux_sym_283 (σ • Z) := by
    intro Z
    rw [aux_eq_lem_12628 (h.aux_sym_7739 p) (h.aux_sym_2198 p) (⟨h.W.act, h.W.fld_1840⟩ : aux_sym_3844.AuxStruct247 (aux_sym_4202 aux_sym_247) h.W.M)
      (by intro g' κ _ S; exact h.aux_sym_8677 p g' S) σ U.s.aux_sym_283 Z, h_step_44857]
    rfl
  have hb : ∀ (Y : h.W.M.F) (m : (h.aux_sym_7739 p).T.toAuxStruct262.X),
      (h.aux_sym_7739 p).aux_sym_195.b Y m = (h.aux_sym_7739 p).aux_sym_195.b (σ • Y) ((h.aux_sym_2198 p).aux_decl_812 σ m) :=
    fun Y m => (MeasureGaloisNs222.aux_sym_1591 h p σ Y m).symm
  have e1 : (h.aux_sym_7739 p).aux_sym_195.b ((auxDef_8594 h.toExt).φ (k • y))
      (aux_sym_7026 (h.aux_sym_7739 p) U.s.aux_sym_283 (A • ((auxDef_8594 h.toExt).φ (k • u) ⊞₂ (auxDef_8594 h.toExt).φ (k • w)))) =
      (h.aux_sym_7739 p).aux_sym_195.b (σ • (auxDef_8594 h.toExt).φ (k • y)) (aux_sym_7026 (h.aux_sym_7739 p) U.s.aux_sym_283
        (A • (σ • (auxDef_8594 h.toExt).φ (k • u) ⊞₂ σ • (auxDef_8594 h.toExt).φ (k • w)))) := by
    rw [hb, h_step_45986, GaloisNumberFieldNs58.eq_of_nnreal_lem_258 h.toExt]
  have e2 : (h.aux_sym_7739 p).aux_sym_195.b ((auxDef_8594 h.toExt).φ (k • y))
      (aux_sym_7026 (h.aux_sym_7739 p) U.s.aux_sym_283 (A • (auxDef_8594 h.toExt).φ (k • u))) =
      (h.aux_sym_7739 p).aux_sym_195.b (σ • (auxDef_8594 h.toExt).φ (k • y)) (aux_sym_7026 (h.aux_sym_7739 p) U.s.aux_sym_283
        (A • σ • (auxDef_8594 h.toExt).φ (k • u))) := by
    rw [hb, h_step_45986, GaloisNumberFieldNs58.eq_of_nnreal_lem_373 h.toExt]
  have h_step_36281 : ∀ x : h.W.M.F, U.s.auxDef_274.b y (U.s.auxDef_274.aux_sym_344 x) = U.s.auxDef_274.b (k • y) (U.s.auxDef_274.aux_sym_344 (k • x)) :=
    fun x => by rw [aux_sym_10207.AuxNs2966.aux_sym_3378 U.s.auxDef_274 k x, aux_sym_10207.AuxNs2966.aux_sym_1591 U.s.auxDef_274 k y]
  have hvol : ∀ x : h.W.M.F, U.s.auxDef_274.aux_sym_10069 (U.s.auxDef_274.aux_sym_344 x) = 0 := fun x => by
    show U.s.auxDef_274.aux_sym_195.aux_sym_10069 (U.s.auxDef_274.aux_sym_195.fld_2693 x.aux_sym_2728) = 0
    rw [aux_sym_4249.aux_sym_9762.aux_eq_lem_679]
    exact aux_sym_6440.aux_eq_zero_lem_991 (MeasureIntegrableNs25.aux_sym_1852 h.toExt) x
  rw [h_step_36281, h_step_36281, GaloisNumberFieldNs58.eq_of_nnreal_lem_258 h.toExt, GaloisNumberFieldNs58.eq_of_nnreal_lem_373 h.toExt,
    U.s.aux_eq_lem_13128 (k • y) (hvol _), U.s.aux_eq_lem_13128 (k • y) (hvol _), U.s.aux_eq_lem_4694, U.s.aux_eq_lem_4694, h_step_1371, h_step_8936,
    hg, e1, e2]
  have key : 0 ≤ (A : ℝ) * U.θ * (6 * ρ + 5 * U.θ) :=
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg A) U.fld_2680.le) (by linarith [U.fld_2680])
  linarith [h_step_42453, hst', hγ, key]

end AuxStruct10

end aux_sym_10207.AuxNs1824
