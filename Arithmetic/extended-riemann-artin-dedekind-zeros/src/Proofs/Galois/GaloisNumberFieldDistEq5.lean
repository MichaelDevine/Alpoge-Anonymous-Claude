module

public import Proofs.Galois.GaloisNumberFieldDist10
public import Proofs.Measure.MeasureGaloisNumberField131

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {p : aux_sym_360 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace AuxStruct10

private theorem aux_eq_lem_9514 (g : aux_sym_4202 aux_sym_247) (x : h.W.M.F) : (g • x).aux_sym_181 = x.aux_sym_181 := by
  rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_14757]

private theorem aux_eq_zero_lem_675 (g : aux_sym_4202 aux_sym_247) : g • (0 : h.W.M.F) = 0 := by
  rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_sym_4690]

private theorem aux_eq_lem_897 (g : aux_sym_4202 aux_sym_247) (x : h.W.M.F) : aux_sym_2804 (g • x) = aux_sym_2804 x := by
  show dist (g • x) 0 = dist x 0
  conv_lhs => rw [← aux_eq_zero_lem_675 (h := h) g]
  exact _root_.dist_smul g x 0

private theorem aux_eq_lem_6324 (g : aux_sym_4202 aux_sym_247) (x x' : h.W.M.F) : g • (x ⊞₂ x') = g • x ⊞₂ g • x' := by
  simp only [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_10995]

private theorem aux_lem_28810 (x : h.W.M.F) : (auxDef_8594 h.toExt).φ x =
    aux_sym_3844.aux_decl_926 (aux_decl_406 (aux_lem_7224 h.toExt)) (fun B => aux_lem_32529 (aux_lem_7224 h.toExt) Unit B) x := rfl

private theorem aux_eq_lem_15240 (x : h.W.M.F) : ((auxDef_8594 h.toExt).φ x).aux_sym_181 = x.aux_sym_181 := by
  rw [aux_lem_28810]
  exact aux_sym_1256.aux_eq_lem_761 _ _ x

private theorem dist_eq_lem_19 (x x' : h.W.M.F) :
    dist ((auxDef_8594 h.toExt).φ x) ((auxDef_8594 h.toExt).φ x') = dist x x' := by
  rw [aux_lem_28810, aux_lem_28810]
  exact (aux_sym_3844.aux_lem_16599 _ _).dist_eq x x'

private theorem aux_eq_lem_5282 (x : h.W.M.F) : aux_sym_2804 ((auxDef_8594 h.toExt).φ x) = aux_sym_2804 x := by
  rw [aux_lem_28810]
  exact aux_sym_1256.aux_eq_lem_7493 _ _ x

private theorem aux_eq_lem_1102 (x x' : h.W.M.F) :
    (auxDef_8594 h.toExt).φ (x ⊞₂ x') = (auxDef_8594 h.toExt).φ x ⊞₂ (auxDef_8594 h.toExt).φ x' := by
  rw [aux_lem_28810, aux_lem_28810, aux_lem_28810]
  exact aux_sym_3844.aux_sym_1736 _ _ x x'

private theorem aux_eq_lem_15055 (g : aux_sym_4202 aux_sym_247) (x : h.W.M.F) :
    (auxDef_8594 h.toExt).φ (g • x) = aux_sym_240 g • (auxDef_8594 h.toExt).φ x :=
  aux_eq_lem_10108 (aux_lem_7224 h.toExt) g x

private theorem aux_lem_24961 (g : aux_sym_4202 aux_sym_247) {Λ : (h.aux_sym_7739 p).T.toAuxStruct262.X} (hΛ : (h.aux_sym_2198 p).aux_decl_812 g Λ = Λ)
    (x : h.W.M.F) (n : (h.aux_sym_7739 p).T.toAuxStruct262.X) :
    (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_5421 Λ (g • x) ((h.aux_sym_2198 p).aux_decl_812 g n) =
      (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_5421 Λ x n := by
  have e1 := MeasureGaloisNs222.aux_sym_1591 h p g x n
  have e2 := MeasureGaloisNs222.aux_sym_1591 h p g x Λ
  rw [hΛ] at e2
  show (h.aux_sym_195 p).b (g • x) ((h.aux_sym_2198 p).aux_decl_812 g n) - (h.aux_sym_195 p).b (g • x) Λ =
    (h.aux_sym_195 p).b x n - (h.aux_sym_195 p).b x Λ
  rw [AuxStruct53.aux_eq_lem_22, e1, e2]

private theorem aux_eq_lem_5966 (g : aux_sym_4202 aux_sym_247) (n : (h.aux_sym_7739 p).T.toAuxStruct262.X) :
    (h.aux_sym_7739 p).aux_sym_195.aux_sym_10069 ((h.aux_sym_2198 p).aux_decl_812 g n) = (h.aux_sym_7739 p).aux_sym_195.aux_sym_10069 n :=
  (h.aux_sym_2198 p).aux_sym_10069 g n.pt.2

private theorem aux_eq_lem_13630 (s : AuxNs343 h p) (g : aux_sym_4202 aux_sym_247) : (h.aux_sym_2198 p).aux_decl_812 (aux_sym_240 g) s.aux_sym_283 = s.aux_sym_283 :=
  AuxNs423.ext (Subtype.ext (s.aux_sym_35 g))

private theorem aux_eq_lem_9263 (s : AuxNs343 h p) : aux_sym_79 s.aux_lem_10371.2 AuxNs423.o = s.aux_sym_283 :=
  AuxNs423.ext (Subtype.ext (aux_eq_lem_1187 s.aux_lem_10371.2))

private theorem aux_eq_zero_lem_1857 (s : AuxNs343 h p) {m : s.auxDef_274.X} (hm : s.auxDef_274.aux_sym_10069 m = 0) :
    (h.aux_sym_7739 p).aux_sym_195.aux_sym_10069 (aux_sym_79 s.aux_lem_10371.2 m) = 0 := by
  have h0 : (h.aux_sym_7739 p).T.toAuxStruct262.aux_sym_10069 s.aux_sym_283.pt.1 = 0 := s.aux_lem_10371.1
  have hm' : ((h.aux_sym_7739 p).T.aux_sym_4025 s.aux_sym_283.pt.1 s.aux_lem_10371.2).toAuxStruct262.aux_sym_10069 m.pt.1 = 0 := hm
  rw [card_eq_lem_6 s.aux_lem_10371.2 m.pt.2, h0] at hm'
  have e : (h.aux_sym_7739 p).T.toAuxStruct262.aux_sym_10069 (aux_sym_79 s.aux_lem_10371.2 m).pt.1 = (h.aux_sym_7739 p).T.toAuxStruct262.aux_sym_10069 m.pt.1 :=
    congrArg (h.aux_sym_7739 p).T.toAuxStruct262.aux_sym_10069 (aux_eq_lem_5090 s.aux_lem_10371.2 m)
  exact e.trans (by simpa using hm')

private theorem aux_sym_2190 {𝔏 X : Type*} [aux_sym_7861 𝔏] [MetricSpace X] (S : AuxNs6320 𝔏 X) {Λ M : X}
    (hΛ : Λ ∈ S.Z) (hM : M ∈ S.Z) {a a' : aux_sym_6440 𝔏} (ha : auxDef_1821 a) (ha' : auxDef_1821 a') :
    |S.aux_sym_5421 Λ a M - S.aux_sym_5421 Λ a' M| ≤ dist a a' * dist M Λ := by
  have e := S.aux_sym_2541 M hM Λ hΛ a a' ha ha'
  unfold AuxNs6320.aux_sym_5421
  convert e using 2
  ring

private theorem finset_mem_lem_15 (l : List h.W.M.F) (hl : ∀ x ∈ l, ∃ I : Finset aux_sym_247, AuxNs6681 I x) :
    ∃ J₀ : Finset aux_sym_247, ∀ x ∈ l, AuxNs6681 J₀ x := by
  classical
  induction l with
  | nil => exact ⟨∅, by simp⟩
  | cons a l ih =>
    obtain ⟨I, hI⟩ := hl a (by simp)
    obtain ⟨J, aux_sym_5952⟩ := ih (fun x hx => hl x (by simp [hx]))
    refine ⟨I ∪ J, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hI.mono Finset.subset_union_left
    · exact (aux_sym_5952 x hx).mono Finset.subset_union_right

theorem aux_decl_213 (U : AuxStruct10 h p ℓ A ρ o) {γ : ℝ}
    (hγ : (A * ρ) ^ 2 / (2 * U.t) + (U.e + U.κ) + 8 * A * ρ * U.θ ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ aux_decl_482 h.toExt ℓ o → ∀ z : h.W.M.F, aux_sym_270 h.toExt ρ z →
      AuxNs2807 h.toExt {y} {z} → ∀ m : U.s.auxDef_274.X, U.s.auxDef_274.aux_sym_10069 m = 0 → dist m AuxNs423.o ≤ A * ρ →
        U.s.auxDef_274.b y m + U.s.auxDef_274.b z m - A * γ ≤ U.s.auxDef_274.b (y ⊞₂ z) m := by
  intro y u h_step_241 z hz hyz m hm hmo
  obtain ⟨hy0, -, i, g, hyg, -⟩ := h_step_241
  set S := AuxNs281.auxDef_6411 (h.aux_sym_7739 p) with hS
  set φ := (auxDef_8594 h.toExt).φ with hφ
  obtain ⟨k, I, J, h_step_6299, -, h_step_54914, h_step_50299⟩ := aux_lem_31689 h.toExt hyz g⁻¹ U.I₀
  have h_step_1474 : k • y = g⁻¹ • y := (h_step_54914 y rfl).1
  have h_step_49685 : AuxNs6681 J (k • z) := h_step_50299 z rfl
  obtain ⟨J₀, hJ₀⟩ := finset_mem_lem_15 U.s.aux_sym_9445
    (fun x hx => let ⟨I', _, hI'⟩ := U.s.aux_sym_3399 x hx; ⟨I', hI'⟩)
  obtain ⟨σ, h_step_44857, h_step_5365, aux_sym_2506, h_step_18754, -, h_step_21542⟩ := finset_eq_lem_78 U.s J₀ hJ₀ h_step_6299.symm
  set Λ := U.s.aux_sym_283 with h_step_35466
  set M := (h.aux_sym_2198 p).aux_decl_812 σ ((h.aux_sym_2198 p).aux_decl_812 (aux_sym_240 k) (aux_sym_79 U.s.aux_lem_10371.2 m)) with hM
  have hb : ∀ x : h.W.M.F, U.s.auxDef_274.b x m = S.aux_sym_5421 Λ (σ • φ (k • x)) M := by
    intro x
    rw [U.s.aux_eq_lem_13128 x hm, hM, aux_lem_24961 σ h_step_44857, hφ, aux_eq_lem_15055, aux_lem_24961 (aux_sym_240 k) (aux_eq_lem_13630 U.s k)]
  have h_step_26855 : M ∈ S.Z := by
    show (h.aux_sym_7739 p).aux_sym_195.aux_sym_10069 M = 0
    rw [hM, aux_eq_lem_5966, aux_eq_lem_5966]
    exact aux_eq_zero_lem_1857 U.s hm
  have h_step_45279 : Λ ∈ S.AuxStruct50 := U.s.aux_lem_10371
  have h_step_48838 : Λ ∈ S.Z := S.fld_853 h_step_45279
  have hD : dist M Λ ≤ A * ρ := by
    have e1 : dist M Λ = dist (aux_sym_79 U.s.aux_lem_10371.2 m) Λ := by
      calc dist M Λ = dist ((h.aux_sym_2198 p).aux_decl_812 σ ((h.aux_sym_2198 p).aux_decl_812 (aux_sym_240 k) (aux_sym_79 U.s.aux_lem_10371.2 m)))
            ((h.aux_sym_2198 p).aux_decl_812 σ ((h.aux_sym_2198 p).aux_decl_812 (aux_sym_240 k) Λ)) := by rw [aux_eq_lem_13630 U.s k, h_step_44857]
        _ = dist (aux_sym_79 U.s.aux_lem_10371.2 m) Λ := by
          rw [((h.aux_sym_2198 p).aux_lem_24831 σ).dist_eq, ((h.aux_sym_2198 p).aux_lem_24831 (aux_sym_240 k)).dist_eq]
    have e2 : dist (aux_sym_79 U.s.aux_lem_10371.2 m) Λ = dist m AuxNs423.o := by
      calc dist (aux_sym_79 U.s.aux_lem_10371.2 m) Λ = dist (aux_sym_79 U.s.aux_lem_10371.2 m) (aux_sym_79 U.s.aux_lem_10371.2 AuxNs423.o) := by
            rw [aux_eq_lem_9263 U.s]
        _ = dist m AuxNs423.o := (aux_sym_79 U.s.aux_lem_10371.2).dist_eq m AuxNs423.o
    rw [e1, e2]
    exact hmo
  have hD0 : 0 ≤ dist M Λ := dist_nonneg
  set y₁ := φ (U.aux_sym_3989 i).1 with hy₁
  have h_step_3306 : y₁ ∈ U.Y := (U.mem i).1
  have h_step_49442 : auxDef_1821 y₁ := (U.aux_sym_5172.1 y₁ h_step_3306).1
  set aux_sym_3415 := σ • φ (k • y) with h_step_33655
  set aux_sym_8455 := σ • φ (k • z) with h_step_1054
  have h_step_9231 : auxDef_1821 aux_sym_3415 := by
    show aux_sym_3415.aux_sym_181 = 0
    rw [h_step_33655, aux_eq_lem_9514, aux_eq_lem_15240, aux_eq_lem_9514]
    exact hy0
  have h_step_49814 : aux_sym_8455.aux_sym_181 = 0 := by
    rw [h_step_1054, aux_eq_lem_9514, aux_eq_lem_15240, aux_eq_lem_9514]
    exact hz.1
  have h_step_28759 : aux_sym_2804 aux_sym_8455 ≤ ρ := by
    rw [h_step_1054, aux_eq_lem_897, aux_eq_lem_5282, aux_eq_lem_897]
    exact hz.2
  have h_step_26833 : AuxNs6681 aux_sym_2506 aux_sym_8455 := h_step_21542 (k • z) h_step_49685
  obtain ⟨h_step_48239, h_step_21722, h_step_14485, h_step_27296, h_step_36570⟩ := aux_lem_29105 h.toExt h_step_49814 h_step_26833 U.fld_2680
  have h_step_49578 : aux_sym_2804 h_step_48239 ≤ ρ + U.θ := by
    have := dist_triangle h_step_48239 aux_sym_8455 0
    have e : aux_sym_2804 h_step_48239 = dist h_step_48239 0 := rfl
    have e' : aux_sym_2804 aux_sym_8455 = dist aux_sym_8455 0 := rfl
    rw [dist_comm] at h_step_36570
    linarith
  have h_step_16013 : U.t • h_step_48239 ∈ finsetDef_49 h.toExt U.r' := by
    refine ⟨AuxNs6320.of_nnreal_lem_359 h_step_21722 U.t, ?_, ?_, aux_sym_2506, h_step_18754, ?_⟩
    · obtain ⟨a, ha⟩ := h_step_14485
      exact ⟨U.t * a, ha.smul U.t⟩
    · rw [aux_sym_10020.aux_eq_lem_14871]
      calc (U.t : ℝ) * aux_sym_2804 h_step_48239 ≤ U.t * (ρ + U.θ) := mul_le_mul_of_nonneg_left h_step_49578 U.t.2
        _ ≤ U.r' := U.aux_sym_3801
    · intro g' I' hg' hd
      have e := h_step_27296 g' I' hg' hd
      rw [AuxStruct53.aux_eq_lem_22] at e ⊢
      rw [AuxStruct53.eq_of_nnreal_lem_290, e]
  have hsup := AuxNs6320.AuxNs99.aux_decl_213 S h_step_45279 U.aux_sym_940 U.aux_sym_5172 U.adm h_step_3306 h_step_21722 h_step_14485 U.aux_sym_2130 h_step_16013 h_step_26855
  have hdy : dist aux_sym_3415 y₁ ≤ U.θ := by
    have hfix : σ • y₁ = y₁ := h_step_5365 (U.aux_sym_3989 i).1 (U.aux_sym_1635 i).1
    rw [h_step_33655, ← hfix, _root_.dist_smul, hy₁, dist_eq_lem_19, h_step_1474]
    have e1 : dist (g⁻¹ • y) (ℓ i).1 = dist y (g • (ℓ i).1) := by
      rw [← _root_.dist_smul g, smul_inv_smul]
    have e2 := dist_triangle (g⁻¹ • y) (ℓ i).1 (U.aux_sym_3989 i).1
    have aux_sym_7858 := (U.aux_sym_3679 i).1
    rw [dist_comm (U.aux_sym_3989 i).1] at aux_sym_7858
    linarith
  have h_step_24935 : dist aux_sym_8455 h_step_48239 ≤ U.θ := h_step_36570
  have hdb : dist (aux_sym_3415 ⊞₂ aux_sym_8455) (y₁ ⊞₂ h_step_48239) ≤ 2 * U.θ := by
    have := dist_lem_19 aux_sym_3415 aux_sym_8455 y₁ h_step_48239
    linarith
  have aux_sym_903 : σ • φ (k • (y ⊞₂ z)) = aux_sym_3415 ⊞₂ aux_sym_8455 := by
    rw [aux_eq_lem_6324, hφ, aux_eq_lem_1102, aux_eq_lem_6324]
  have h_step_6347 : auxDef_1821 (aux_sym_3415 ⊞₂ aux_sym_8455) := by
    show (aux_sym_3415 ⊞₂ aux_sym_8455).aux_sym_181 = 0
    rw [aux_sym_6440.aux_eq_lem_2289, h_step_9231, h_step_49814, add_zero]
  have h_step_28460 : auxDef_1821 (y₁ ⊞₂ h_step_48239) := by
    show (y₁ ⊞₂ h_step_48239).aux_sym_181 = 0
    rw [aux_sym_6440.aux_eq_lem_2289, h_step_49442, h_step_21722, add_zero]
  have l1 := aux_sym_2190 S h_step_48838 h_step_26855 h_step_9231 h_step_49442
  have aux_sym_1247 := aux_sym_2190 S h_step_48838 h_step_26855 h_step_49814 h_step_21722
  have aux_sym_2187 := aux_sym_2190 S h_step_48838 h_step_26855 h_step_28460 h_step_6347
  rw [dist_comm] at aux_sym_2187
  rw [hb y, hb z, hb (y ⊞₂ z), aux_sym_903]
  have hθ := U.fld_2680
  have h_step_32906 : 0 ≤ (A : ℝ) * ρ := hD0.trans hD
  have m1 : dist aux_sym_3415 y₁ * dist M Λ ≤ U.θ * (A * ρ) :=
    mul_le_mul hdy hD hD0 hθ.le
  have aux_sym_1112 : dist aux_sym_8455 h_step_48239 * dist M Λ ≤ U.θ * (A * ρ) :=
    mul_le_mul h_step_24935 hD hD0 hθ.le
  have aux_sym_9946 : dist (aux_sym_3415 ⊞₂ aux_sym_8455) (y₁ ⊞₂ h_step_48239) * dist M Λ ≤ 2 * U.θ * (A * ρ) :=
    mul_le_mul hdb hD hD0 (by linarith)
  have hq : dist Λ M ^ 2 / (2 * U.t) ≤ (A * ρ) ^ 2 / (2 * U.t) := by
    have ht : (0 : ℝ) < 2 * U.t := by have := U.aux_sym_2130; positivity
    apply div_le_div_of_nonneg_right _ ht.le
    rw [dist_comm]
    exact pow_le_pow_left₀ hD0 hD 2
  have a1 := (abs_le.1 l1).2
  have a2 := (abs_le.1 aux_sym_1247).2
  have a3 := (abs_le.1 aux_sym_2187).2
  nlinarith [mul_nonneg hθ.le h_step_32906]

end AuxStruct10

end aux_sym_10207.AuxNs1824
