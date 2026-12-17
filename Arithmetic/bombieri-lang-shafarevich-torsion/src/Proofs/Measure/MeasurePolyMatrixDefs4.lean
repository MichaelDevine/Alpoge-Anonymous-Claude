module

public import Proofs.Measure.MeasurePolyMatrixEq3
import Proofs.Matrix.MatrixEnnrealNnreal3
import Proofs.Matrix.MatrixLinearMapRingHom11
import Proofs.Measure.MeasureIntegrableIntegralLe28

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M N : aux_sym_3844.{0} K}

structure AuxNs368 (M N : aux_sym_3844.{0} K) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  aux_sym_1511 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), app ι (A ⊔ B) = app ι A ⊔ app ι B
  aux_sym_2216 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι), app κ (A.map t) = (app ι A).map t
  aux_sym_10973 : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, B ≤ A → aux_sym_3844.aux_sym_6360 (app ι A) - aux_sym_3844.aux_sym_6360 (app ι B) ≤ aux_sym_3844.aux_sym_6360 A - aux_sym_3844.aux_sym_6360 B
  aux_sym_7875 : ∀ ι [Fintype ι], app ι ⊥ = ⊥
theorem AuxNs368.le_of_matrix_lem_164 (π : AuxNs368 M N) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    π.app ι (B.aux_sym_254 t) ≤ (π.app κ B).aux_sym_254 t :=
  AuxStruct26.Sub.iff_of_matrix_lem_7.1 ((π.aux_sym_2216 t _).ge.trans ((π.app κ).mono (AuxStruct26.Sub.le_of_matrix_lem_3 t B)))
private theorem AuxNs368.i_sup_eq_lem_71 (π : AuxNs368 M N) {ι J : Type} [Fintype ι] [Fintype J] (A : J → M.Sub ι) :
    π.app ι (⨆ j, A j) = ⨆ j, π.app ι (A j) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact Finset.apply_sup_eq_sup_comp (π.app ι) π.aux_sym_1511 (π.aux_sym_7875 ι)
private theorem AuxNs368.aux_le_lem_5587 (π : AuxNs368 M N) {J : Type} [Fintype J] {A : J → M.Sub Unit} {A' : J → N.Sub Unit}
    (h : ∀ j, π.app Unit (A j) ≤ A' j) : π.app J (aux_sym_3244 A) ≤ aux_sym_3244 A' :=
  le_iInf fun j => ((π.app J).mono (iInf_le _ j)).trans ((π.le_of_matrix_lem_164 _ _).trans (AuxStruct26.Sub.aux_lem_427 _ (h j)))
private theorem AuxNs368.aux_le_lem_10410 (π : AuxNs368 M N) {k : ℕ} {D : AuxStruct29 M k} {D' : AuxStruct29 N k} (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) (e e' : ℕ) :
    π.app _ (D.aux_sym_10797 e e') ≤ D'.aux_sym_10797 e e' := by
  have aux_sym_9676 : ∀ e, π.app _ (D.aux_decl_973 e) ≤ D'.aux_decl_973 e := fun e => le_iInf fun v => by
    refine ((π.app _).mono (iInf_le _ v)).trans ((π.aux_sym_2216 _ _).trans_le ?_)
    rw [hg, hR]
    exact AuxStruct26.Sub.aux_lem_91 _ (π.aux_le_lem_5587 fun j => hz v _)
  have h_step_5875 : ∀ e e', π.app _ (D.aux_decl_813 e e') ≤ D'.aux_decl_813 e e' := fun e e' =>
    (π.i_sup_eq_lem_71 _).trans_le (iSup_mono fun i => (π.aux_sym_2216 _ _).trans_le (AuxStruct26.Sub.aux_lem_91 _ (aux_sym_9676 e)))
  have h_step_10213 : D'.aux_sym_5734 = D.aux_sym_5734 := by rw [AuxStruct29.aux_sym_5734, AuxStruct29.aux_sym_5734, hR]
  have hl : D'.aux_sym_6066 = D.aux_sym_6066 := by rw [AuxStruct29.aux_sym_6066, AuxStruct29.aux_sym_6066, hg, hR]
  rw [AuxStruct29.aux_sym_10797, AuxStruct29.aux_sym_10797, h_step_10213, hl]
  exact (π.le_of_matrix_lem_164 _ _).trans (AuxStruct26.Sub.aux_lem_427 _ (h_step_5875 _ _))
private theorem aux_lem_15416 [Infinite K] {k : ℕ} (D : AuxStruct29 M k) {R : Fin k → ℕ} (hR : ∀ v, D.R v ≤ R v) :
    ∃ D' : AuxStruct29 M k, D'.g = D.g ∧ D'.z = D.z ∧ D'.R = R ∧ ∀ p, D'.aux_sym_228.aux_sym_347 p = D.aux_sym_228.aux_sym_347 p := by
  refine ⟨{ D with R := R, int := fun v => (D.int v).mono (hR v) }, rfl, rfl, rfl, fun p => ?_⟩
  simpa using sum_eq_lem_482 D { D with R := R, int := fun v => (D.int v).mono (hR v) } (Function.Embedding.refl _) 0
    (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp) (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
theorem AuxNs368.aux_sym_10062 [Infinite K] (π : AuxNs368 M N) {k : ℕ} (D : AuxStruct29 M k) (D' : AuxStruct29 N k) (hg : D'.g = D.g)
    (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    π.app Unit ((D.aux_sym_228.aux_sym_347 p).step a) ≤ (D'.aux_sym_228.aux_sym_347 p).step a := by
  obtain ⟨E, aux_sym_4126, aux_sym_10607, h_step_7086, h_step_4559⟩ := aux_lem_15416 D (R := D.R ⊔ D'.R) fun v => le_sup_left
  obtain ⟨E', h_step_4019, h_step_40474, h_step_31153, h_step_20656⟩ := aux_lem_15416 D' (R := D.R ⊔ D'.R) fun v => le_sup_right
  have hR : E'.R = E.R := h_step_31153.trans h_step_7086.symm
  have idx : E'.aux_sym_204 a = E.aux_sym_204 a := by rw [AuxStruct29.aux_sym_204, AuxStruct29.aux_sym_204, AuxStruct29.aux_sym_5734, AuxStruct29.aux_sym_5734, hR]
  rw [← h_step_4559, ← h_step_20656, AuxStruct29.aux_eq_lem_9634, AuxStruct29.aux_eq_lem_9634, idx, AuxStruct29.aux_eq_lem_8791 _ _ hp, AuxStruct29.aux_eq_lem_8791 _ _ hp, π.aux_sym_2216]
  exact AuxStruct26.Sub.aux_lem_91 _ (π.aux_le_lem_10410 (by rw [aux_sym_4126, h_step_4019, hg]) hR (by rwa [aux_sym_10607, h_step_40474]) _ _)

abbrev aux_sym_273 (A B : M.Sub Unit) (h : B ≤ A) : aux_sym_3844.{0} K := M.toAuxStruct328.aux_sym_273 A B h (aux_sym_3844.aux_ne_lem_71 _ _)
private theorem aux_eq_lem_10768 (ι : Type) [Fintype ι] (A : M.Sub Unit) : (aux_sym_3244 fun _ : ι => A) = A.pow ι :=
  AuxStruct26.Sub.ext fun x => (aux_iff_lem_857 _ x).trans AuxStruct26.Sub.aux_lem_614.symm
private theorem aux_iff_lem_376 {A B : M.Sub Unit} (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit → M.W) : x ∈ AuxStruct26.submoduleComapDef_6 A B (aux_sym_3844.auxDef_14174 h ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ aux_sym_3244 fun _ => A) ⊔ aux_sym_3244 fun _ => B).1 := by
  rw [aux_eq_lem_10768, aux_eq_lem_10768, ← AuxNs1697.aux_eq_lem_10935 (h := h), AuxNs1697.aux_iff_lem_1343]
  rfl
theorem aux_lem_8555 (A B : M.Sub Unit) (h : B ≤ A) : ∃ r : ∀ (ι : Type) [Fintype ι], M.Sub ι →o (aux_sym_273 A B h).Sub ι,
    ∀ ι [Fintype ι] (S : M.Sub ι) (x : ι × Unit → M.W), x ∈ AuxStruct26.submoduleComapDef_6 A B (r ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ aux_sym_3244 fun _ => A) ⊔ aux_sym_3244 fun _ => B).1 :=
  ⟨aux_sym_3844.auxDef_14174 h, fun _ _ => aux_iff_lem_376 h⟩
def aux_sym_81 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : M.Sub ι →o (aux_sym_273 A B h).Sub ι :=
  (aux_lem_8555 A B h).choose ι
theorem aux_lem_823 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : aux_sym_81 A B h ι = aux_sym_3844.auxDef_14174 h ι :=
  OrderHom.ext _ _ (funext fun S => AuxStruct328.aux_injective_lem_7 (AuxStruct26.Sub.ext fun x =>
    ((aux_lem_8555 A B h).choose_spec ι S x).trans (aux_iff_lem_376 h S x).symm))
theorem aux_lem_26527 (A B : M.Sub Unit) (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι) : aux_sym_3844.aux_sym_6360 (aux_sym_81 A B h ι S) =
    aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ aux_sym_3244 fun _ => A) - aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ aux_sym_3244 fun _ => B) := by
  rw [aux_lem_823, aux_eq_lem_10768, aux_eq_lem_10768]
  exact aux_sym_3844.aux_eq_lem_3470 h S
theorem aux_surjective_lem_26 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] :
    Function.Surjective (aux_sym_81 A B h ι) := by
  rw [aux_lem_823]
  exact aux_sym_3844.aux_surjective_lem_58 h
theorem aux_lem_6425 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : AuxNs639 fun a => aux_sym_81 A B h Unit (x.step a) := by
  rw [aux_lem_823]
  exact (aux_sym_3844.auxDef_7096 h x).aux_sym_6511
def aux_decl_647 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : (aux_sym_273 A B h).F := (aux_lem_6425 A B h x).aux_sym_4638
theorem aux_eq_lem_3995 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : aux_decl_647 A B h x = aux_sym_3844.auxDef_7096 h x :=
  aux_sym_6440.ext (funext fun a => congrArg (fun r => r (x.step a)) (aux_lem_823 A B h Unit))
theorem aux_eq_lem_10599 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) :
    (aux_decl_647 A B h x).aux_sym_181 = aux_sym_6129 (aux_sym_6440.aux_sym_294 A) x - aux_sym_6129 (aux_sym_6440.aux_sym_294 B) x := by
  have : Fact (B ≤ A) := ⟨h⟩
  rw [aux_eq_lem_3995, ← aux_sym_6440.aux_eq_lem_6573]
  exact (congrArg aux_sym_6440.aux_sym_181 (AuxNs1697.aux_lem_31626 x)).trans (aux_sym_6440.aux_eq_lem_4859 _ _ _ _)
theorem dist_le_lem_251 (A B : M.Sub Unit) (h : B ≤ A) (x y : M.F) :
    dist (aux_decl_647 A B h x) (aux_decl_647 A B h y) ≤ dist x y := by
  rw [aux_eq_lem_3995, aux_eq_lem_3995]
  exact ((aux_sym_3844.aux_lem_26409 h).dist_le_mul x y).trans_eq (by simp)
theorem aux_eq_lem_5797 (B : M.Sub Unit) :
    ∃ π : AuxNs368 M (aux_sym_273 ⊤ B le_top), ∀ ι [Fintype ι], π.app ι = aux_sym_81 ⊤ B le_top ι := by
  refine ⟨{
    app := aux_sym_3844.auxDef_14174 le_top
    aux_sym_1511 S T := aux_sym_3844.aux_eq_lem_6947 le_top (le_top.trans AuxStruct26.Sub.aux_eq_lem_10144.ge)
    aux_sym_2216 t S := aux_sym_3844.eq_of_matrix_lem_115 le_top t (le_top.trans AuxStruct26.Sub.aux_eq_lem_10144.ge)
    aux_sym_10973 {ι} _ S T l := ?_
    aux_sym_7875 := aux_sym_3844.aux_eq_lem_7548 le_top }, fun ι _ => (aux_lem_823 ⊤ B le_top ι).symm⟩
  have mono : aux_sym_3844.aux_sym_6360 (M := M) (T ⊓ B.pow ι) ≤ aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ B.pow ι) :=
    aux_sym_3844.aux_sym_4351.monotone (inf_le_inf_right _ l)
  refine (congrArg₂ (· - ·) (aux_sym_3844.aux_eq_lem_3470 le_top S) (aux_sym_3844.aux_eq_lem_3470 le_top T)).trans_le ?_
  rw [AuxStruct26.Sub.aux_eq_lem_10144, inf_top_eq, inf_top_eq]
  linarith
theorem aux_eq_lem_4378 (A : M.Sub Unit) : ∃ π : AuxNs368 (aux_sym_273 A ⊥ bot_le) M,
    ∀ ι [Fintype ι] (S : M.Sub ι), π.app ι (aux_sym_81 A ⊥ bot_le ι S) = S ⊓ aux_sym_3244 fun _ => A := by
  have above : ∀ ι [Fintype ι] (S : M.Sub ι), AuxNs1697.aux_sym_325 (aux_sym_3844.auxDef_14174 (bot_le : ⊥ ≤ A) ι S) = S ⊓ A.pow ι :=
    fun ι _ S => by rw [AuxNs1697.aux_eq_lem_10935, AuxStruct26.Sub.aux_eq_lem_4696, sup_bot_eq]
  have len : ∀ ι [Fintype ι] (T : (M.auxDef_626 ⊥ A bot_le).Sub ι), aux_sym_3844.aux_sym_6360 (AuxNs1697.aux_sym_325 T) = aux_sym_3844.aux_sym_6360 T := fun ι _ T => by
    obtain ⟨S, rfl⟩ := aux_sym_3844.aux_surjective_lem_58 bot_le T
    rw [above, aux_sym_3844.aux_eq_lem_3470, AuxStruct26.Sub.aux_eq_lem_4696, inf_bot_eq, aux_sym_3844.aux_eq_zero_lem_1398, sub_zero]
  refine ⟨{
    app ι _ := ⟨AuxNs1697.aux_sym_325 (h := bot_le), fun _ _ => AuxNs1697.aux_lem_1127.2⟩
    aux_sym_1511 := AuxNs1697.aux_eq_lem_13751
    aux_sym_2216 t S := (AuxNs1697.aux_lem_9703 t S).trans (by rw [AuxStruct26.Sub.aux_eq_lem_4696, sup_bot_eq]; rfl)
    aux_sym_10973 {ι} _ S T _ := (congrArg₂ (· - ·) (len ι S) (len ι T)).le
    aux_sym_7875 ι _ := ?_ }, fun ι _ S => ?_⟩
  · exact (congrArg AuxNs1697.aux_sym_325 (aux_sym_3844.aux_eq_lem_7548 bot_le ι).symm).trans ((above ι ⊥).trans (bot_inf_eq _))
  · rw [aux_lem_823, aux_eq_lem_10768]
    exact above ι S
private theorem dist_eq_lem_103 (A B : M.Sub Unit) [h : Fact (B ≤ A)] (x y : M.F) :
    dist (aux_decl_647 A B h.out x) (aux_decl_647 A B h.out y) = dist (aux_sym_6440.aux_sym_81 B A x) (aux_sym_6440.aux_sym_81 B A y) := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [aux_eq_lem_3995, aux_eq_lem_3995, aux_sym_6440.aux_sym_4449 (aux_sym_6440.aux_sym_81 B A x), ← aux_sym_3844.aux_le_lem_7936 h.out]
  exact aux_sym_6440.aux_sym_4449 _ _
theorem dist_le_lem_176 (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, aux_sym_3844.aux_sym_6360 O ≤ δ →
    dist x y ≤ dist (aux_decl_647 ⊤ O le_top x) (aux_decl_647 ⊤ O le_top y) + ε := by
  obtain ⟨δ, hδ, h⟩ := MeasureIntegrableNs45.dist_le_lem_53 x y hε
  exact ⟨δ, hδ, fun O hO => (h O hO).trans_eq (by rw [← dist_eq_lem_103])⟩
theorem eq_of_nnreal_lem_348 (A B : M.Sub Unit) (h : B ≤ A) (c : ℝ≥0) (x : M.F) : aux_decl_647 A B h (c • x) = c • aux_decl_647 A B h x := by
  rw [aux_eq_lem_3995, aux_eq_lem_3995]
  refine aux_sym_6440.ext (funext fun a => ?_)
  change aux_sym_3844.auxDef_14174 h Unit ((c • x).step a) = (c • aux_sym_3844.auxDef_7096 h x).step a
  simp only [aux_sym_6440.aux_eq_lem_22, aux_sym_6440.aux_lem_33349, aux_sym_6440.aux_sym_7735, apply_ite (aux_sym_3844.auxDef_14174 h Unit), aux_sym_3844.aux_eq_lem_11935,
    aux_sym_3844.aux_eq_lem_7548, aux_sym_3844.aux_eq_lem_4580]
theorem dist_le_lem_206 (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, aux_sym_3844.aux_sym_6360 O ≤ δ →
    dist (aux_decl_647 ⊤ O le_top (x ⊞₂ y)) (aux_decl_647 ⊤ O le_top x ⊞₂ aux_decl_647 ⊤ O le_top y) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := dist_le_lem_176 x y (ε := ε ^ 2 / (2 * dist x y + 1)) (by positivity)
  refine ⟨δ, hδ, fun O hO => (abs_le_of_sq_le_sq' ?_ hε.le).2⟩
  refine (MeasureIntegrableNs45.dist_le_of_nnreal_lem_21 (dist_le_lem_251 ⊤ O le_top) (eq_of_nnreal_lem_348 ⊤ O le_top) x y).trans ?_
  have aux_sym_3679 := h O hO
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)] at aux_sym_3679
  have short := sub_nonneg.2 (dist_le_lem_251 ⊤ O le_top x y)
  nlinarith [mul_nonneg short short]

def AuxNs2532 {I : Type} (𝒰 : Ultrafilter I) {M : I → aux_sym_3844.{0} K} (x : ∀ i, (M i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).aux_decl_133 A) ≤ ε
def AuxNs2594 {I : Type} {𝒰 : Ultrafilter I} {M : I → aux_sym_3844.{0} K} {N : aux_sym_3844.{0} K} (U : aux_sym_3844.AuxNs398 𝒰 M N)
    (x : ∀ i, (M i).F) (y : N.F) : Prop :=
  ∀ A : ℝ → (AuxStruct26.aux_decl_151 fun i => (M i).toAuxStruct26).Sub Unit,
    (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
    ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.hom.app Unit (A b)
end aux_sym_10033
end aux_sym_4249
