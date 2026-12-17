module

public import Proofs.Galois.GaloisNumberFieldDist10
public import Proofs.Metric.DistNnrealFinset15
public import Proofs.Galois.GaloisNumberFieldNnrealEq3
public import Proofs.Measure.MeasureIntegrableGalois
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasurableMeasureIntegralIff3
public import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

namespace IntegralGaloisNs4

section Cone

variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

theorem dist_eq_lem_123 (x : X) : aux_sym_2804 x = dist 0 x := by
  have e := dist_eq_lem_127 (0 : X) x
  rw [aux_sym_3680] at e
  exact e.symm

theorem dist_le_lem_234 (x y : X) : aux_sym_2804 x ≤ aux_sym_2804 y + dist x y := by
  rw [dist_eq_lem_123, dist_eq_lem_123]
  linarith [dist_triangle (0 : X) y x, dist_comm x y]

theorem aux_le_lem_3726 (x y : X) : aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  have e := dist_lem_19 x y 0 0
  rw [aux_sym_3680, dist_comm (x ⊞₂ y), ← dist_eq_lem_123, dist_comm x, dist_comm y, ← dist_eq_lem_123,
    ← dist_eq_lem_123] at e
  exact e

end Cone
section h_step_47628

variable {𝔏 : Type*} [aux_sym_7861 𝔏] {X : Type*} [MetricSpace X] (S : AuxNs6320 𝔏 X)

theorem dist_le_lem_281 {n m : X} (hn : n ∈ S.Z) (hm : m ∈ S.Z) {y y' : aux_sym_6440 𝔏} (hy : auxDef_1821 y)
    (hy' : auxDef_1821 y') : |S.aux_sym_5421 n y m - S.aux_sym_5421 n y' m| ≤ dist y y' * dist m n := by
  have e := S.aux_sym_2541 m hm n hn y y' hy hy'
  have h1 : S.aux_sym_5421 n y m - S.aux_sym_5421 n y' m = (S.b y m - S.b y' m) - (S.b y n - S.b y' n) := by
    unfold AuxNs6320.aux_sym_5421; ring
  rw [h1]
  exact e

theorem dist_le_lem_212 {n m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : aux_sym_6440 𝔏} (hy : auxDef_1821 y) :
    |S.aux_sym_5421 n y m - S.aux_sym_5421 n y m'| ≤ aux_sym_2804 y * dist m m' := by
  have e := S.aux_sym_2541 m hm m' hm' y 0 hy aux_sym_6440.aux_sym_8397
  rw [S.aux_sym_4556 m hm, S.aux_sym_4556 m' hm'] at e
  have h1 : S.aux_sym_5421 n y m - S.aux_sym_5421 n y m' = (S.b y m - 0) - (S.b y m' - 0) := by
    unfold AuxNs6320.aux_sym_5421; ring
  rw [h1, dist_eq_lem_123, dist_comm 0 y]
  exact e

theorem le_of_dist_nnreal_lem_3 {Λ : X} (hΛ : Λ ∈ S.AuxStruct50) {A : ℝ≥0} {ρ θ E : ℝ} (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ)
    {y z u w y' z' u' w' : aux_sym_6440 𝔏} (aux_sym_1371 : auxDef_1821 y) (aux_sym_7755 : auxDef_1821 z) (aux_sym_1945 : auxDef_1821 u)
    (aux_sym_4323 : auxDef_1821 w) (h_step_24022 : auxDef_1821 y') (h_step_3497 : auxDef_1821 z') (h_step_17205 : auxDef_1821 u') (h_step_46098 : auxDef_1821 w')
    (aux_sym_8322 : dist y y' ≤ θ) (aux_sym_9322 : dist z z' ≤ θ) (du : dist u u' ≤ θ) (aux_sym_1254 : dist w w' ≤ θ)
    (ny : aux_sym_2804 y' ≤ ρ) (aux_sym_3087 : aux_sym_2804 u' ≤ ρ) (nz : aux_sym_2804 z ≤ ρ) (aux_sym_9502 : aux_sym_2804 w ≤ ρ)
    (h' : S.aux_sym_5421 Λ (y' ⊞₂ z') (S.R Λ (A • (u' ⊞₂ w'))) ≤
      S.aux_sym_5421 Λ y' (S.R Λ (A • u')) + S.aux_sym_5421 Λ z' (S.R Λ (A • (u' ⊞₂ w'))) + E) :
    S.aux_sym_5421 Λ (y ⊞₂ z) (S.R Λ (A • (u ⊞₂ w))) ≤
      S.aux_sym_5421 Λ y (S.R Λ (A • u)) + S.aux_sym_5421 Λ z (S.R Λ (A • (u ⊞₂ w))) +
        (E + A * θ * (20 * ρ + 10 * θ)) := by
  have aux_sym_5944 : Λ ∈ S.Z := S.fld_853 hΛ
  have aux_sym_3044 : ∀ {a b : aux_sym_6440 𝔏}, auxDef_1821 a → auxDef_1821 b → auxDef_1821 (a ⊞₂ b) := fun ha hb => by
    unfold auxDef_1821 at *
    rw [aux_sym_6440.aux_eq_lem_2289, ha, hb, add_zero]
  have cs : ∀ {a : aux_sym_6440 𝔏}, auxDef_1821 a → auxDef_1821 (A • a) := fun ha => AuxNs6320.of_nnreal_lem_359 ha A
  have mem : ∀ {a : aux_sym_6440 𝔏}, auxDef_1821 a → S.R Λ a ∈ S.Z := fun ha => S.fld_336 Λ hΛ _ ha
  have aux_sym_9196 : ∀ {a : aux_sym_6440 𝔏}, auxDef_1821 a → dist (S.R Λ (A • a)) Λ = A * aux_sym_2804 a := fun ha => by
    rw [S.dist_fld_6 Λ hΛ _ (cs ha), aux_sym_10020.aux_eq_lem_14871]
  have h_step_46248 : ∀ {a b : aux_sym_6440 𝔏}, auxDef_1821 a → auxDef_1821 b →
      dist (S.R Λ (A • a)) (S.R Λ (A • b)) ≤ A * dist a b := fun ha hb => by
    rw [← aux_sym_10020.dist_eq_of_nnreal_lem]
    exact S.dist_fld_7 Λ hΛ _ _ (cs ha) (cs hb)
  have aux_sym_4 : (0 : ℝ) ≤ A := A.2
  have h_step_37433 : aux_sym_2804 y ≤ ρ + θ := by linarith [dist_le_lem_234 y y']
  have h_step_47767 : aux_sym_2804 z' ≤ ρ + θ := by linarith [dist_le_lem_234 z' z, dist_comm z z']
  have h_step_32774 : aux_sym_2804 (u ⊞₂ w) ≤ 2 * ρ + θ := by
    linarith [aux_le_lem_3726 u w, dist_le_lem_234 u u']
  have h_step_5617 : aux_sym_2804 (u' ⊞₂ w') ≤ 2 * ρ + θ := by
    linarith [aux_le_lem_3726 u' w', dist_le_lem_234 w' w, dist_comm w w']
  have h_step_13113 : aux_sym_2804 (y' ⊞₂ z') ≤ 2 * ρ + θ := by linarith [aux_le_lem_3726 y' z']
  have h_step_52903 : dist (y ⊞₂ z) (y' ⊞₂ z') ≤ 2 * θ := by linarith [dist_lem_19 y z y' z']
  have h_step_56135 : dist (u ⊞₂ w) (u' ⊞₂ w') ≤ 2 * θ := by linarith [dist_lem_19 u w u' w']
  have aux_sym_10896 := dist_le_lem_281 S aux_sym_5944 (mem (cs (aux_sym_3044 aux_sym_1945 aux_sym_4323))) (aux_sym_3044 aux_sym_1371 aux_sym_7755) (aux_sym_3044 h_step_24022 h_step_3497)
  rw [aux_sym_9196 (aux_sym_3044 aux_sym_1945 aux_sym_4323)] at aux_sym_10896
  have h_step_17386 := aux_sym_10896.trans (mul_le_mul h_step_52903 (mul_le_mul_of_nonneg_left h_step_32774 aux_sym_4)
    (mul_nonneg aux_sym_4 (aux_sym_6881 _)) (by linarith))
  have aux_sym_8738 := dist_le_lem_212 S (n := Λ) (mem (cs (aux_sym_3044 aux_sym_1945 aux_sym_4323))) (mem (cs (aux_sym_3044 h_step_17205 h_step_46098))) (aux_sym_3044 h_step_24022 h_step_3497)
  have h_step_46001 := aux_sym_8738.trans (mul_le_mul h_step_13113 ((h_step_46248 (aux_sym_3044 aux_sym_1945 aux_sym_4323) (aux_sym_3044 h_step_17205 h_step_46098)).trans
    (mul_le_mul_of_nonneg_left h_step_56135 aux_sym_4)) dist_nonneg (by linarith))
  have aux_sym_4538 := dist_le_lem_281 S aux_sym_5944 (mem (cs h_step_17205)) h_step_24022 aux_sym_1371
  rw [aux_sym_9196 h_step_17205] at aux_sym_4538
  have h_step_34803 := aux_sym_4538.trans (mul_le_mul ((dist_comm y' y).trans_le aux_sym_8322) (mul_le_mul_of_nonneg_left aux_sym_3087 aux_sym_4)
    (mul_nonneg aux_sym_4 (aux_sym_6881 _)) hθ)
  have aux_sym_7311 := dist_le_lem_212 S (n := Λ) (mem (cs h_step_17205)) (mem (cs aux_sym_1945)) aux_sym_1371
  have h_step_49343 := aux_sym_7311.trans (mul_le_mul h_step_37433 ((h_step_46248 h_step_17205 aux_sym_1945).trans
    (mul_le_mul_of_nonneg_left ((dist_comm u' u).trans_le du) aux_sym_4)) dist_nonneg (by linarith))
  have aux_sym_2110 := dist_le_lem_281 S aux_sym_5944 (mem (cs (aux_sym_3044 h_step_17205 h_step_46098))) h_step_3497 aux_sym_7755
  rw [aux_sym_9196 (aux_sym_3044 h_step_17205 h_step_46098)] at aux_sym_2110
  have h_step_29973 := aux_sym_2110.trans (mul_le_mul ((dist_comm z' z).trans_le aux_sym_9322) (mul_le_mul_of_nonneg_left h_step_5617 aux_sym_4)
    (mul_nonneg aux_sym_4 (aux_sym_6881 _)) hθ)
  have eg := dist_le_lem_212 S (n := Λ) (mem (cs (aux_sym_3044 h_step_17205 h_step_46098))) (mem (cs (aux_sym_3044 aux_sym_1945 aux_sym_4323))) aux_sym_7755
  have h_step_56154 := eg.trans (mul_le_mul nz ((h_step_46248 (aux_sym_3044 h_step_17205 h_step_46098) (aux_sym_3044 aux_sym_1945 aux_sym_4323)).trans
    (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le h_step_56135) aux_sym_4)) dist_nonneg hρ)
  have hfin : 2 * θ * (A * (2 * ρ + θ)) + (2 * ρ + θ) * (A * (2 * θ)) + θ * (A * ρ) +
      (ρ + θ) * (A * θ) + θ * (A * (2 * ρ + θ)) + ρ * (A * (2 * θ)) ≤
      A * θ * (20 * ρ + 10 * θ) := by
    nlinarith [mul_nonneg (mul_nonneg aux_sym_4 hθ) hρ, mul_nonneg (mul_nonneg aux_sym_4 hθ) hθ]
  linarith [(abs_sub_le_iff.1 h_step_17386).1, (abs_sub_le_iff.1 h_step_46001).1, (abs_sub_le_iff.1 h_step_34803).1,
    (abs_sub_le_iff.1 h_step_49343).1, (abs_sub_le_iff.1 h_step_29973).1, (abs_sub_le_iff.1 h_step_56154).1]

end h_step_47628
section Ext

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem aux_eq_lem_3287 (g : aux_sym_4202 aux_sym_247) (x y : h.W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  simp only [AuxStruct53.aux_eq_lem_22]
  exact h.W.aux_eq_lem_10995 g x y

theorem eq_of_nnreal_lem_295 (g : aux_sym_4202 aux_sym_247) (t : ℝ≥0) (x : h.W.M.F) : g • (t • x) = t • (g • x) := by
  simp only [AuxStruct53.aux_eq_lem_22]
  exact h.W.eq_of_nnreal_lem_290 g t x

theorem aux_eq_lem_9573 (g : aux_sym_4202 aux_sym_247) (x : h.W.M.F) : (g • x).aux_sym_181 = x.aux_sym_181 := by
  simp only [AuxStruct53.aux_eq_lem_22]
  exact h.W.aux_eq_lem_14757 g x

theorem dist_eq_lem_134 (g : aux_sym_4202 aux_sym_247) (x y : h.W.M.F) : dist (g • x) (g • y) = dist x y :=
  (h.W.aux_lem_11934 g).dist_eq x y

theorem aux_eq_zero_lem_1916 (g : aux_sym_4202 aux_sym_247) : g • (0 : h.W.M.F) = 0 := by
  rw [AuxStruct53.aux_eq_lem_22]
  exact h.W.aux_sym_4690 g

theorem aux_lem_32242 (g : aux_sym_4202 aux_sym_247) (x : h.W.M.F) : aux_sym_2804 (g • x) = aux_sym_2804 x := by
  rw [dist_eq_lem_123, dist_eq_lem_123]
  conv_lhs => rw [← aux_eq_zero_lem_1916 g]
  exact dist_eq_lem_134 g 0 x

theorem aux_lem_13566 (g : aux_sym_4202 aux_sym_247) {y : h.W.M.F} {R : ℝ} (hy : aux_sym_740 y R) : aux_sym_740 (g • y) R :=
  ⟨by rw [AuxStruct53.aux_eq_lem_22, h.W.aux_sym_4406, hy.1]; simp,
    fun a ha => by rw [AuxStruct53.aux_eq_lem_22, h.W.aux_sym_4406, hy.2 a ha]; simp⟩

theorem of_nnreal_finset_lem_11 {K : Finset aux_sym_247} {x : h.W.M.F} (hx : AuxNs6681 K x) (c : ℝ≥0) :
    AuxNs6681 K (c • x) := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [AuxStruct53.aux_eq_lem_22] at e ⊢
  rw [AuxStruct53.eq_of_nnreal_lem_290, e]

theorem aux_lem_19667 : ∀ l : List h.W.M.F, (∀ z ∈ l, ∃ I : Finset aux_sym_247, AuxNs6681 I z) →
    ∃ J : Finset aux_sym_247, ∀ z ∈ l, AuxNs6681 J z
  | [], _ => ⟨∅, by simp⟩
  | a :: l, hl => by
    obtain ⟨I, hI⟩ := hl a (by simp)
    obtain ⟨J, aux_sym_5952⟩ := aux_lem_19667 l (fun z hz => hl z (by simp [hz]))
    refine ⟨I ∪ J, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hI.mono Finset.subset_union_left
    · exact (aux_sym_5952 z hz).mono Finset.subset_union_right

theorem aux_eq_lem_1102 (x y : h.W.M.F) : (auxDef_8594 h).φ (x ⊞₂ y) = (auxDef_8594 h).φ x ⊞₂ (auxDef_8594 h).φ y :=
  aux_sym_3844.aux_sym_1736 (aux_decl_406 (aux_lem_7224 h)) (fun A => aux_lem_32529 (aux_lem_7224 h) Unit A) x y

theorem eq_of_nnreal_lem_170 (t : ℝ≥0) (x : h.W.M.F) : (auxDef_8594 h).φ (t • x) = t • (auxDef_8594 h).φ x :=
  aux_sym_3844.aux_sym_10195 (aux_decl_406 (aux_lem_7224 h)) (fun A => aux_lem_32529 (aux_lem_7224 h) Unit A) t x

theorem dist_eq_lem_19 (x y : h.W.M.F) : dist ((auxDef_8594 h).φ x) ((auxDef_8594 h).φ y) = dist x y :=
  (aux_sym_3844.aux_lem_16599 (aux_decl_406 (aux_lem_7224 h)) (fun A => aux_lem_32529 (aux_lem_7224 h) Unit A)).dist_eq x y

theorem aux_lem_9532 : (auxDef_8594 h).φ 0 = 0 :=
  aux_sym_3844.aux_eq_zero_lem_1355 (aux_decl_406 (aux_lem_7224 h)) (fun A => aux_lem_32529 (aux_lem_7224 h) Unit A)

theorem aux_eq_lem_15240 (x : h.W.M.F) : ((auxDef_8594 h).φ x).aux_sym_181 = x.aux_sym_181 := by
  have e := aux_sym_3844.aux_eq_lem_3425 (aux_decl_406 (aux_lem_7224 h)) (fun A => aux_lem_32529 (aux_lem_7224 h) Unit A) x
  unfold aux_sym_6440.aux_sym_181
  exact congrArg (fun μ => ∫ a, a ∂μ) e

theorem aux_eq_lem_5282 (x : h.W.M.F) : aux_sym_2804 ((auxDef_8594 h).φ x) = aux_sym_2804 x := by
  rw [dist_eq_lem_123, dist_eq_lem_123]
  conv_lhs => rw [← aux_lem_9532 (h := h)]
  exact dist_eq_lem_19 0 x

end Ext
section Block

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {p : aux_sym_360 L}

def aux_sym_5466 (h : AuxStruct6 L) : aux_sym_3844.AuxStruct247 (aux_sym_4202 aux_sym_247) h.W.M := ⟨h.W.act, h.W.fld_1840⟩

theorem aux_lem_10990 {Λ : (h.aux_sym_7739 p).T.toAuxStruct262.X} (σ : aux_sym_4202 aux_sym_247) (hσ : (h.aux_sym_2198 p).aux_decl_812 σ Λ = Λ)
    (Y X : h.W.M.F) :
    (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_5421 Λ (σ • Y) ((AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R Λ (σ • X)) =
      (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_5421 Λ Y ((AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R Λ X) := by
  have hR : (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R Λ (σ • X) =
      (h.aux_sym_2198 p).aux_decl_812 σ ((AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R Λ X) := by
    show aux_sym_7026 (h.aux_sym_7739 p) Λ (σ • X) = (h.aux_sym_2198 p).aux_decl_812 σ (aux_sym_7026 (h.aux_sym_7739 p) Λ X)
    rw [aux_eq_lem_12628 (h.aux_sym_7739 p) (h.aux_sym_2198 p) (aux_sym_5466 h) (h.aux_sym_8677 p) σ Λ X, hσ]
    rfl
  have hb : ∀ n, (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).b (σ • Y) ((h.aux_sym_2198 p).aux_decl_812 σ n) =
      (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).b Y n := fun n => AuxStruct6.aux_sym_1591 h p σ Y n
  have h_step_36294 : (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).b (σ • Y) Λ = (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).b Y Λ := by
    have e := hb Λ
    rwa [hσ] at e
  unfold AuxNs6320.aux_sym_5421
  rw [hR, hb, h_step_36294]

theorem aux_eq_lem_10826 (s : AuxNs343 h p) (Y X : h.W.M.F) :
    s.auxDef_274.b Y (s.auxDef_274.aux_sym_344 X) = (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_5421 s.aux_sym_283 ((auxDef_8594 h.toExt).φ Y)
      ((AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R s.aux_sym_283 ((auxDef_8594 h.toExt).φ X)) := by
  have aux_sym_6589 : s.auxDef_274.aux_sym_10069 (s.auxDef_274.aux_sym_344 X) = 0 := by
    show s.auxDef_274.aux_sym_195.aux_sym_10069 (s.auxDef_274.aux_sym_195.fld_2693 X.aux_sym_2728) = 0
    have hm : aux_sym_127 (h.W.M.Sub Unit) = 1 := h.W.mass
    rw [aux_sym_9762.aux_eq_lem_679, aux_sym_6440.aux_eq_zero_lem_991 hm]
  rw [s.aux_eq_lem_13128 Y aux_sym_6589, s.aux_eq_lem_4694 X]
  rfl

end Block
end IntegralGaloisNs4

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {p : aux_sym_360 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace AuxStruct10

theorem aux_sym_60 (U : AuxStruct10 h p ℓ A ρ o) {γ : ℝ}
    (hγ : (A * (ρ + U.θ) + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + A * U.θ * (20 * ρ + 10 * U.θ) ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ aux_decl_482 h.toExt ℓ o → ∀ z w : h.W.M.F, aux_sym_270 h.toExt ρ z →
      aux_sym_270 h.toExt ρ w → AuxNs2807 h.toExt {y, u} {z, w} →
        U.s.auxDef_274.b (y ⊞₂ z) (U.s.auxDef_274.aux_sym_344 (A • (u ⊞₂ w))) ≤
          U.s.auxDef_274.b y (U.s.auxDef_274.aux_sym_344 (A • u)) + U.s.auxDef_274.b z (U.s.auxDef_274.aux_sym_344 (A • (u ⊞₂ w))) + A * γ := by
  intro y u h_step_241 z w hz hw hap
  obtain ⟨hy0, hu0, i, g, hyg, h_step_2567⟩ := h_step_241
  obtain ⟨k, I, J, aux_sym_5952, -, hA, hB⟩ := aux_lem_31689 h.toExt hap g⁻¹ U.I₀
  obtain ⟨h_step_1474, -⟩ := hA y (by simp)
  obtain ⟨hku, -⟩ := hA u (by simp)
  have h_step_49685 : AuxNs6681 J (k • z) := hB z (by simp)
  have h_step_20801 : AuxNs6681 J (k • w) := hB w (by simp)
  have h_step_22640 : 0 ≤ ρ := (aux_sym_6881 z).trans hz.2
  have h_step_54337 : 0 ≤ U.θ := U.fld_2680.le
  have h_step_55918 : ∀ Y X : h.W.M.F,
      U.s.auxDef_274.b (k • Y) (U.s.auxDef_274.aux_sym_344 (k • X)) = U.s.auxDef_274.b Y (U.s.auxDef_274.aux_sym_344 X) := fun Y X => by
    rw [aux_sym_10207.AuxNs2966.aux_sym_3378, aux_sym_10207.AuxNs2966.aux_sym_1591]
  rw [← h_step_55918 (y ⊞₂ z), ← h_step_55918 y, ← h_step_55918 z]
  simp only [IntegralGaloisNs4.aux_eq_lem_3287, IntegralGaloisNs4.eq_of_nnreal_lem_295]
  rw [IntegralGaloisNs4.aux_eq_lem_10826, IntegralGaloisNs4.aux_eq_lem_10826, IntegralGaloisNs4.aux_eq_lem_10826]
  simp only [IntegralGaloisNs4.aux_eq_lem_1102, IntegralGaloisNs4.eq_of_nnreal_lem_170]
  have aux_sym_10234 : (k • z).aux_sym_181 = 0 := by rw [IntegralGaloisNs4.aux_eq_lem_9573]; exact hz.1
  have hw1 : (k • w).aux_sym_181 = 0 := by rw [IntegralGaloisNs4.aux_eq_lem_9573]; exact hw.1
  obtain ⟨z₂, h_step_39164, h_step_46052, h_step_12160, h_step_31997⟩ := aux_lem_29105 h.toExt aux_sym_10234 h_step_49685 U.fld_2680
  obtain ⟨w₂, h_step_23416, h_step_19764, h_step_25452, h_step_5509⟩ := aux_lem_29105 h.toExt hw1 h_step_20801 U.fld_2680
  obtain ⟨J₀, hJ₀⟩ := IntegralGaloisNs4.aux_lem_19667 U.s.aux_sym_9445 (fun z hz => (U.s.aux_sym_3399 z hz).imp fun _ hI => hI.2)
  obtain ⟨σ, h_step_44857, h_step_37952, aux_sym_2506, h_step_54295, -, h_step_21542⟩ := finset_eq_lem_78 U.s J₀ hJ₀ aux_sym_5952.symm
  obtain ⟨aux_sym_5761, h_step_31856⟩ := (auxDef_8594 h.toExt).spec J
  have aux_sym_3399 : ∀ x : h.W.M.F, AuxNs6681 J x → auxDef_1821 x → auxDef_9217 x → aux_sym_2804 x ≤ ρ + U.θ →
      auxDef_1821 (σ • (auxDef_8594 h.toExt).φ x) ∧ auxDef_9217 (σ • (auxDef_8594 h.toExt).φ x) ∧
        aux_sym_2804 (σ • (auxDef_8594 h.toExt).φ x) ≤ ρ + U.θ ∧
        ∀ c : ℝ≥0, c * (ρ + U.θ) ≤ U.r' → c • (σ • (auxDef_8594 h.toExt).φ x) ∈ finsetDef_49 h.toExt U.r' := by
    intro x hxJ hxc hxb hxn
    obtain ⟨a, ha⟩ := hxb
    have aux_sym_822 : auxDef_1821 (σ • (auxDef_8594 h.toExt).φ x) := by
      show (σ • (auxDef_8594 h.toExt).φ x).aux_sym_181 = 0
      rw [IntegralGaloisNs4.aux_eq_lem_9573, IntegralGaloisNs4.aux_eq_lem_15240]
      exact hxc
    have aux_sym_3409 : aux_sym_740 (σ • (auxDef_8594 h.toExt).φ x) a := by
      refine IntegralGaloisNs4.aux_lem_13566 σ ?_
      rw [h_step_31856 x hxJ]
      exact IntegralGaloisNs4.aux_lem_13566 aux_sym_5761 ha
    have aux_sym_8270 : aux_sym_2804 (σ • (auxDef_8594 h.toExt).φ x) ≤ ρ + U.θ := by
      rw [IntegralGaloisNs4.aux_lem_32242, IntegralGaloisNs4.aux_eq_lem_5282]
      exact hxn
    refine ⟨aux_sym_822, ⟨a, aux_sym_3409⟩, aux_sym_8270, fun c hc => ⟨AuxNs6320.of_nnreal_lem_359 aux_sym_822 c, ⟨c * a, aux_sym_3409.smul c⟩, ?_, aux_sym_2506,
      h_step_54295, IntegralGaloisNs4.of_nnreal_finset_lem_11 (h_step_21542 x hxJ) c⟩⟩
    rw [aux_sym_10020.aux_eq_lem_14871]
    exact (mul_le_mul_of_nonneg_left aux_sym_8270 c.2).trans hc
  have h_step_4816 : aux_sym_2804 z₂ ≤ ρ + U.θ := by
    linarith [IntegralGaloisNs4.dist_le_lem_234 z₂ (k • z), IntegralGaloisNs4.aux_lem_32242 k z, hz.2, dist_comm z₂ (k • z)]
  have h_step_7760 : aux_sym_2804 w₂ ≤ ρ + U.θ := by
    linarith [IntegralGaloisNs4.dist_le_lem_234 w₂ (k • w), IntegralGaloisNs4.aux_lem_32242 k w, hw.2, dist_comm w₂ (k • w)]
  obtain ⟨h_step_23556, h_step_31788, h_step_17053, h_step_2801⟩ := aux_sym_3399 z₂ h_step_12160 h_step_39164 h_step_46052 h_step_4816
  obtain ⟨h_step_26928, -, h_step_42531, h_step_11295⟩ := aux_sym_3399 w₂ h_step_25452 h_step_23416 h_step_19764 h_step_7760
  have h_step_41310 : auxDef_1821 ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1) := (U.aux_sym_5172.1 _ (U.mem i).1).1
  have h_step_27011 : auxDef_1821 ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).2) := by
    have e := (U.aux_sym_5172.1 _ (U.mem i).2.1).1
    unfold auxDef_1821 at e ⊢
    rw [aux_sym_6440.aux_sym_1080] at e
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast U.aux_sym_10029
    have h_step_37854 : (A : ℝ) ≠ 0 := by linarith
    exact (mul_eq_zero.1 e).resolve_left h_step_37854
  have hst := AuxNs6320.AuxNs99.aux_sym_60 (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)) U.s.aux_lem_10371 U.aux_sym_940 U.aux_sym_5172 U.adm
    (ρ := ρ + U.θ) (U.mem i).2.2.1 h_step_27011 h_step_23556 h_step_31788 h_step_17053 h_step_26928 h_step_42531 (h_step_11295 A U.aux_sym_4136) U.aux_sym_2130
    (h_step_2801 U.t U.aux_sym_3801) U.aux_sym_2272 U.fld_2906
  have h_step_36081 : σ • (auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1 = (auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1 :=
    h_step_37952 _ (U.aux_sym_1635 i).1
  have h_step_54519 : σ • (auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).2 = (auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).2 :=
    h_step_37952 _ (U.aux_sym_1635 i).2
  have e1 : (auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1 ⊞₂ σ • (auxDef_8594 h.toExt).φ z₂ =
      σ • ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1 ⊞₂ (auxDef_8594 h.toExt).φ z₂) := by
    rw [IntegralGaloisNs4.aux_eq_lem_3287, h_step_36081]
  have e2 : A • ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).2 ⊞₂ σ • (auxDef_8594 h.toExt).φ w₂) =
      σ • (A • ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).2 ⊞₂ (auxDef_8594 h.toExt).φ w₂)) := by
    rw [IntegralGaloisNs4.eq_of_nnreal_lem_295, IntegralGaloisNs4.aux_eq_lem_3287, h_step_54519]
  rw [e1, e2, IntegralGaloisNs4.aux_lem_10990 σ h_step_44857, IntegralGaloisNs4.aux_lem_10990 σ h_step_44857] at hst
  have aux_sym_1123 : ∀ x : h.W.M.F, x.aux_sym_181 = 0 → auxDef_1821 ((auxDef_8594 h.toExt).φ (k • x)) := fun x hx => by
    show ((auxDef_8594 h.toExt).φ (k • x)).aux_sym_181 = 0
    rw [IntegralGaloisNs4.aux_eq_lem_15240, IntegralGaloisNs4.aux_eq_lem_9573]
    exact hx
  have aux_sym_6769 : ∀ x : h.W.M.F, auxDef_1821 x → auxDef_1821 ((auxDef_8594 h.toExt).φ x) := fun x hx => by
    show ((auxDef_8594 h.toExt).φ x).aux_sym_181 = 0
    rw [IntegralGaloisNs4.aux_eq_lem_15240]
    exact hx
  have aux_sym_5730 : dist ((auxDef_8594 h.toExt).φ (k • y)) ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1) ≤ U.θ := by
    rw [IntegralGaloisNs4.dist_eq_lem_19, h_step_1474]
    have e : dist (g⁻¹ • y) (ℓ i).1 = dist y (g • (ℓ i).1) := by
      rw [← IntegralGaloisNs4.dist_eq_lem_134 g, smul_inv_smul]
    linarith [dist_triangle (g⁻¹ • y) (ℓ i).1 (U.aux_sym_3989 i).1, (U.aux_sym_3679 i).1, dist_comm (ℓ i).1 (U.aux_sym_3989 i).1]
  have aux_sym_1596 : dist ((auxDef_8594 h.toExt).φ (k • u)) ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).2) ≤ U.θ := by
    rw [IntegralGaloisNs4.dist_eq_lem_19, hku]
    have e : dist (g⁻¹ • u) (ℓ i).2 = dist u (g • (ℓ i).2) := by
      rw [← IntegralGaloisNs4.dist_eq_lem_134 g, smul_inv_smul]
    linarith [dist_triangle (g⁻¹ • u) (ℓ i).2 (U.aux_sym_3989 i).2, (U.aux_sym_3679 i).2, dist_comm (ℓ i).2 (U.aux_sym_3989 i).2]
  have aux_sym_5989 : dist ((auxDef_8594 h.toExt).φ (k • z)) ((auxDef_8594 h.toExt).φ z₂) ≤ U.θ := by
    rw [IntegralGaloisNs4.dist_eq_lem_19]; exact h_step_31997
  have aux_sym_4404 : dist ((auxDef_8594 h.toExt).φ (k • w)) ((auxDef_8594 h.toExt).φ w₂) ≤ U.θ := by
    rw [IntegralGaloisNs4.dist_eq_lem_19]; exact h_step_5509
  have aux_sym_4386 : aux_sym_2804 ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1) ≤ ρ := by
    rw [IntegralGaloisNs4.aux_eq_lem_5282]; exact (U.norm_le i).1
  have aux_sym_6170 : aux_sym_2804 ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).2) ≤ ρ := by
    rw [IntegralGaloisNs4.aux_eq_lem_5282]; exact (U.norm_le i).2
  have h_step_54634 : aux_sym_2804 ((auxDef_8594 h.toExt).φ (k • z)) ≤ ρ := by
    rw [IntegralGaloisNs4.aux_eq_lem_5282, IntegralGaloisNs4.aux_lem_32242]; exact hz.2
  have h_step_46635 : aux_sym_2804 ((auxDef_8594 h.toExt).φ (k • w)) ≤ ρ := by
    rw [IntegralGaloisNs4.aux_eq_lem_5282, IntegralGaloisNs4.aux_lem_32242]; exact hw.2
  have ht := IntegralGaloisNs4.le_of_dist_nnreal_lem_3 (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)) U.s.aux_lem_10371 h_step_22640 h_step_54337 (aux_sym_1123 y hy0) (aux_sym_1123 z hz.1)
    (aux_sym_1123 u hu0) (aux_sym_1123 w hw.1) h_step_41310 (aux_sym_6769 z₂ h_step_39164) h_step_27011 (aux_sym_6769 w₂ h_step_23416) aux_sym_5730 aux_sym_5989 aux_sym_1596 aux_sym_4404 aux_sym_4386 aux_sym_6170 h_step_54634 h_step_46635 hst
  linarith [ht, hγ]

end AuxStruct10
end aux_sym_10207.AuxNs1824
