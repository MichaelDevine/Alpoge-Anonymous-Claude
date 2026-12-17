module
public import Proofs.Measure.MeasurePolyMatrixEq16
import Proofs.Matrix.MatrixEnnrealNnreal15
import Proofs.Matrix.MatrixSubmoduleRingHom6
import Proofs.Measure.MeasureIntegrableIntegralLe75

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
  AuxStruct26.Sub.iff_of_matrix_lem_7.1 ((π.aux_sym_2216 t _).symm.trans_le ((π.app κ).mono (AuxStruct26.Sub.le_of_matrix_lem_3 t B)))
private theorem AuxNs368.i_sup_eq_lem_71 (π : AuxNs368 M N) {ι J : Type} [Fintype ι] [Fintype J] (A : J → M.Sub ι) :
    π.app ι (⨆ j, A j) = ⨆ j, π.app ι (A j) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  refine Finset.induction_on Finset.univ (by rw [Finset.sup_empty, Finset.sup_empty, π.aux_sym_7875]) ?_
  intro j s _ ih
  rw [Finset.sup_insert, Finset.sup_insert, π.aux_sym_1511, ih]
private theorem AuxNs368.aux_le_lem_5587 (π : AuxNs368 M N) {J : Type} [Fintype J] {A : J → M.Sub Unit} {A' : J → N.Sub Unit}
    (h : ∀ j, π.app Unit (A j) ≤ A' j) : π.app J (aux_sym_3244 A) ≤ aux_sym_3244 A' := by
  unfold aux_sym_3244
  exact le_iInf fun j => ((π.app J).mono (iInf_le _ j)).trans
    ((π.le_of_matrix_lem_164 _ _).trans (AuxStruct26.Sub.aux_lem_427 _ (h j)))
private theorem AuxNs368.aux_le_lem_10410 (π : AuxNs368 M N) {k : ℕ} {D : AuxStruct29 M k} {D' : AuxStruct29 N k} (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) (e e' : ℕ) :
    π.app _ (D.aux_sym_10797 e e') ≤ D'.aux_sym_10797 e e' := by
  have hl : D'.aux_sym_6066 = D.aux_sym_6066 := by simp only [AuxStruct29.aux_sym_6066, hg, hR]
  have h_step_10213 : D'.aux_sym_5734 = D.aux_sym_5734 := by simp only [AuxStruct29.aux_sym_5734, hR]
  unfold AuxStruct29.aux_sym_10797
  rw [hl, h_step_10213]
  refine (π.le_of_matrix_lem_164 _ _).trans (AuxStruct26.Sub.aux_lem_427 _ ?_)
  unfold AuxStruct29.aux_decl_813
  rw [π.i_sup_eq_lem_71]
  refine iSup_mono fun i => ?_
  rw [π.aux_sym_2216]
  refine AuxStruct26.Sub.aux_lem_91 _ ?_
  unfold AuxStruct29.aux_decl_973
  refine le_iInf fun v => ((π.app _).mono (iInf_le _ v)).trans ?_
  rw [π.aux_sym_2216, hg, hR]
  exact AuxStruct26.Sub.aux_lem_91 _ (π.aux_le_lem_5587 fun j => hz v _)
private theorem aux_lem_15416 [Infinite K] {k : ℕ} (D : AuxStruct29 M k) {R : Fin k → ℕ} (hR : ∀ v, D.R v ≤ R v) :
    ∃ D' : AuxStruct29 M k, D'.g = D.g ∧ D'.z = D.z ∧ D'.R = R ∧ ∀ p, D'.aux_sym_228.aux_sym_347 p = D.aux_sym_228.aux_sym_347 p := by
  have hi : ∀ v, AuxNs2652 (D.z v) (R v) := fun v => ⟨(D.int v).1,
    top_unique ((D.int v).2.1.ge.trans ((D.z v).anti (by simp [hR v]))),
    eq_bot_iff.2 (((D.z v).anti (by simp [hR v])).trans (D.int v).2.2.le)⟩
  refine ⟨⟨D.g, D.det, D.aux_sym_6434, D.z, R, hi⟩, rfl, rfl, rfl, fun p => ?_⟩
  have e := sum_eq_lem_482 D ⟨D.g, D.det, D.aux_sym_6434, D.z, R, hi⟩ (Function.Embedding.refl _) 0
    (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => aux_sym_6440.ext (funext fun a => by simp))
    (fun w hw => (hw ⟨w, rfl⟩).elim) p 1 one_ne_zero
  rw [one_smul] at e
  rw [e]
  exact aux_sym_6440.ext (funext fun a => by simp)
theorem AuxNs368.aux_sym_10062 [Infinite K] (π : AuxNs368 M N) {k : ℕ} (D : AuxStruct29 M k) (D' : AuxStruct29 N k) (hg : D'.g = D.g)
    (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    π.app Unit ((D.aux_sym_228.aux_sym_347 p).step a) ≤ (D'.aux_sym_228.aux_sym_347 p).step a := by
  obtain ⟨D₁, g₁, z₁, R₁, f₁⟩ := aux_lem_15416 D (R := fun v => max (D.R v) (D'.R v)) fun v => le_max_left _ _
  obtain ⟨D₂, g₂, z₂, R₂, f₂⟩ := aux_lem_15416 D' (R := fun v => max (D.R v) (D'.R v)) fun v => le_max_right _ _
  have hi : D₂.aux_sym_204 a = D₁.aux_sym_204 a := by simp only [AuxStruct29.aux_sym_204, AuxStruct29.aux_sym_5734, R₁, R₂]
  rw [← f₁, ← f₂, AuxStruct29.aux_eq_lem_9634, AuxStruct29.aux_eq_lem_9634, AuxStruct29.aux_eq_lem_8791 _ _ hp, AuxStruct29.aux_eq_lem_8791 _ _ hp, hi,
    π.aux_sym_2216]
  exact AuxStruct26.Sub.aux_lem_91 _ (π.aux_le_lem_10410 (by rw [g₁, g₂, hg]) (R₂.trans R₁.symm)
    (by simp only [z₁, z₂]; exact hz) _ _)

private theorem aux_eq_lem_10768 (ι : Type) [Fintype ι] (A : M.Sub Unit) : (aux_sym_3244 fun _ : ι => A) = A.pow ι :=
  AuxStruct26.Sub.ext fun x => (aux_iff_lem_857 _ x).trans AuxStruct26.Sub.aux_lem_614.symm

abbrev aux_sym_273 (A B : M.Sub Unit) (h : B ≤ A) : aux_sym_3844.{0} K := M.toAuxStruct328.aux_sym_273 A B h (aux_sym_3844.aux_ne_lem_71 _ _)
private theorem aux_iff_lem_376 {A B : M.Sub Unit} (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit → M.W) : x ∈ AuxStruct26.submoduleComapDef_6 A B (aux_sym_3844.auxDef_14174 h ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ aux_sym_3244 fun _ => A) ⊔ aux_sym_3244 fun _ => B).1 := by
  rw [aux_eq_lem_10768, aux_eq_lem_10768]
  exact (congrArg (x ∈ ·.1) (AuxNs1697.aux_eq_lem_2710 h S)).to_iff.trans AuxNs1697.aux_lem_25174
theorem aux_lem_8555 (A B : M.Sub Unit) (h : B ≤ A) : ∃ r : ∀ (ι : Type) [Fintype ι], M.Sub ι →o (aux_sym_273 A B h).Sub ι,
    ∀ ι [Fintype ι] (S : M.Sub ι) (x : ι × Unit → M.W), x ∈ AuxStruct26.submoduleComapDef_6 A B (r ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ aux_sym_3244 fun _ => A) ⊔ aux_sym_3244 fun _ => B).1 :=
  ⟨fun ι _ => aux_sym_3844.auxDef_14174 h ι, fun _ _ S x => aux_iff_lem_376 h S x⟩
def aux_sym_81 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : M.Sub ι →o (aux_sym_273 A B h).Sub ι :=
  (aux_lem_8555 A B h).choose ι
theorem aux_lem_823 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : aux_sym_81 A B h ι = aux_sym_3844.auxDef_14174 h ι :=
  OrderHom.ext _ _ <| funext fun S => AuxStruct328.aux_injective_lem_7 <| AuxStruct26.Sub.ext fun x =>
    ((aux_lem_8555 A B h).choose_spec ι S x).trans (aux_iff_lem_376 h S x).symm
theorem aux_lem_26527 (A B : M.Sub Unit) (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι) : aux_sym_3844.aux_sym_6360 (aux_sym_81 A B h ι S) =
    aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ aux_sym_3244 fun _ => A) - aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ aux_sym_3244 fun _ => B) := by
  rw [aux_lem_823]
  exact (aux_sym_3844.aux_eq_lem_3470 h S).trans (by rw [aux_eq_lem_10768, aux_eq_lem_10768])
theorem aux_surjective_lem_26 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] :
    Function.Surjective (aux_sym_81 A B h ι) :=
  aux_lem_823 A B h ι ▸ aux_sym_3844.aux_surjective_lem_58 h
theorem aux_lem_6425 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : AuxNs639 fun a => aux_sym_81 A B h Unit (x.step a) := by
  rw [aux_lem_823]
  exact (aux_sym_3844.auxDef_7096 h x).aux_sym_6511
def aux_decl_647 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : (aux_sym_273 A B h).F := (aux_lem_6425 A B h x).aux_sym_4638
theorem aux_eq_lem_3995 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : aux_decl_647 A B h x = aux_sym_3844.auxDef_7096 h x :=
  aux_sym_6440.ext (funext fun a => by rw [aux_decl_647, AuxNs639.aux_sym_1662, aux_lem_823]; rfl)
theorem aux_eq_lem_10599 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) :
    (aux_decl_647 A B h x).aux_sym_181 = aux_sym_6129 (aux_sym_6440.aux_sym_294 A) x - aux_sym_6129 (aux_sym_6440.aux_sym_294 B) x := by
  have : Fact (B ≤ A) := ⟨h⟩
  rw [aux_eq_lem_3995]
  exact (congrArg aux_sym_6440.aux_sym_181 (AuxNs1697.aux_lem_31626 x)).trans
    ((aux_sym_6440.aux_eq_lem_4859 _ _ _ _).trans (aux_sym_6440.aux_eq_lem_6573 B A x))
private theorem dist_eq_lem_103 (A B : M.Sub Unit) [h : Fact (B ≤ A)] (x y : M.F) :
    dist (aux_decl_647 A B h.out x) (aux_decl_647 A B h.out y) = dist (aux_sym_6440.aux_sym_81 B A x) (aux_sym_6440.aux_sym_81 B A y) := by
  rw [aux_eq_lem_3995, aux_eq_lem_3995]
  exact (congrArg₂ dist (AuxNs1697.aux_lem_31626 x) (AuxNs1697.aux_lem_31626 y)).trans
    (aux_sym_6440.dist_eq_lem_38 _ _ _ (AuxNs1697.auxDef_8949 h.out).map_inf _ _)
theorem dist_le_lem_251 (A B : M.Sub Unit) (h : B ≤ A) (x y : M.F) :
    dist (aux_decl_647 A B h x) (aux_decl_647 A B h y) ≤ dist x y := by
  rw [aux_eq_lem_3995, aux_eq_lem_3995]
  exact ((aux_sym_3844.aux_lem_26409 h).dist_le_mul x y).trans_eq (by simp)
theorem aux_eq_lem_5797 (B : M.Sub Unit) :
    ∃ π : AuxNs368 M (aux_sym_273 ⊤ B le_top), ∀ ι [Fintype ι], π.app ι = aux_sym_81 ⊤ B le_top ι := by
  have top : ∀ {ι : Type} [Fintype ι] (S : M.Sub ι), S ≤ AuxStruct26.Sub.pow ι ⊤ := fun S => by
    rw [AuxStruct26.Sub.aux_eq_lem_10144]
    exact le_top
  refine ⟨⟨fun ι _ => aux_sym_81 ⊤ B le_top ι, fun S T => ?_, fun t S => ?_, fun {ι} _ _ _ hST => ?_, fun ι _ => ?_⟩,
    fun _ _ => rfl⟩
  · simp only [aux_lem_823]
    exact aux_sym_3844.aux_eq_lem_6947 _ (top T)
  · simp only [aux_lem_823]
    exact aux_sym_3844.eq_of_matrix_lem_115 _ t (top S)
  · simp only [aux_lem_26527, aux_eq_lem_10768, AuxStruct26.Sub.aux_eq_lem_10144, inf_top_eq]
    linarith [aux_sym_3844.aux_le_lem_1915 (inf_le_inf_right (AuxStruct26.Sub.pow ι B) hST)]
  · simp only [aux_lem_823]
    exact aux_sym_3844.aux_eq_lem_7548 _ ι
theorem aux_eq_lem_4378 (A : M.Sub Unit) : ∃ π : AuxNs368 (aux_sym_273 A ⊥ bot_le) M,
    ∀ ι [Fintype ι] (S : M.Sub ι), π.app ι (aux_sym_81 A ⊥ bot_le ι S) = S ⊓ aux_sym_3244 fun _ => A := by
  have aux_sym_8092 : ∀ {ι : Type} [Fintype ι] (T : (aux_sym_273 A ⊥ bot_le).Sub ι),
      aux_sym_3844.aux_sym_6360 (AuxNs1697.aux_sym_325 (h := bot_le) T) = aux_sym_3844.aux_sym_6360 T := fun T => by
    conv_rhs => rw [← AuxNs1697.aux_eq_lem_9687 T]
    refine Eq.symm ((aux_sym_3844.aux_eq_lem_3470 _ _).trans ?_)
    rw [AuxStruct26.Sub.aux_eq_lem_4696, inf_bot_eq, aux_sym_3844.aux_eq_zero_lem_1398, sub_zero, inf_eq_left.2 (AuxNs1697.aux_le_lem_5062 T)]
  refine ⟨⟨fun ι _ => ⟨AuxNs1697.aux_sym_325 (h := bot_le), fun _ _ => AuxNs1697.aux_lem_1127.2⟩,
    fun S T => AuxNs1697.aux_eq_lem_13751 S T, fun t S => ?_, fun _ => ?_, fun ι _ => ?_⟩, fun ι _ S => ?_⟩
  · exact (AuxNs1697.aux_lem_9703 t S).trans (by rw [AuxStruct26.Sub.aux_eq_lem_4696, sup_bot_eq]; rfl)
  · exact (congrArg₂ (· - ·) (aux_sym_8092 _) (aux_sym_8092 _)).le
  · have e := AuxNs1697.aux_eq_lem_10935 (h := (bot_le : (⊥ : M.Sub Unit) ≤ A)) (⊥ : M.Sub ι)
    rwa [aux_sym_3844.aux_eq_lem_7548, bot_inf_eq, AuxStruct26.Sub.aux_eq_lem_4696, sup_bot_eq] at e
  · rw [aux_lem_823]
    exact (AuxNs1697.aux_eq_lem_10935 _).trans (by rw [AuxStruct26.Sub.aux_eq_lem_4696, sup_bot_eq, aux_eq_lem_10768])
theorem dist_le_lem_176 (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, aux_sym_3844.aux_sym_6360 O ≤ δ →
    dist x y ≤ dist (aux_decl_647 ⊤ O le_top x) (aux_decl_647 ⊤ O le_top y) + ε := by
  obtain ⟨δ, hδ, h⟩ := MeasureIntegrableNs45.dist_le_lem_53 x y hε
  refine ⟨δ, hδ, fun O hO => ?_⟩
  have : Fact (O ≤ ⊤) := ⟨le_top⟩
  rw [dist_eq_lem_103]
  exact h O ((aux_sym_3844.aux_eq_lem_4150 O).trans_le hO)
theorem eq_of_nnreal_lem_348 (A B : M.Sub Unit) (h : B ≤ A) (c : ℝ≥0) (x : M.F) : aux_decl_647 A B h (c • x) = c • aux_decl_647 A B h x :=
  aux_sym_6440.ext <| funext fun a => by
    simp only [aux_decl_647, AuxNs639.aux_sym_1662, aux_sym_6440.aux_eq_lem_22, aux_sym_6440.aux_lem_33349]
    split_ifs
    · simp only [aux_sym_6440.aux_sym_7735]
      split_ifs <;> simp only [aux_lem_823] <;>
        first | exact aux_sym_3844.aux_eq_lem_11935 h Unit | exact aux_sym_3844.aux_eq_lem_7548 h Unit
    · rfl
theorem dist_le_lem_206 (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, aux_sym_3844.aux_sym_6360 O ≤ δ →
    dist (aux_decl_647 ⊤ O le_top (x ⊞₂ y)) (aux_decl_647 ⊤ O le_top x ⊞₂ aux_decl_647 ⊤ O le_top y) ≤ ε := by
  have hd : 0 < 2 * dist x y + 1 := by positivity
  obtain ⟨δ, hδ, h⟩ := dist_le_lem_176 x y (div_pos (pow_pos hε 2) hd)
  refine ⟨δ, hδ, fun O hO => (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_⟩
  have hb := MeasureIntegrableNs45.dist_le_of_nnreal_lem_21 (dist_le_lem_251 ⊤ O le_top) (eq_of_nnreal_lem_348 ⊤ O le_top) x y
  have h1 := h O hO
  have h2 := dist_le_lem_251 ⊤ O le_top x y
  have h4 := div_mul_cancel₀ (ε ^ 2) hd.ne'
  nlinarith [mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.2 h1 : _ ≤ ε ^ 2 / _)
    (add_nonneg dist_nonneg dist_nonneg : 0 ≤ dist x y + dist (aux_decl_647 ⊤ O le_top x) (aux_decl_647 ⊤ O le_top y)),
    div_pos (pow_pos hε 2) hd]

def AuxNs2532 {I : Type} (𝒰 : Ultrafilter I) {M : I → aux_sym_3844.{0} K} (x : ∀ i, (M i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).aux_decl_133 A) ≤ ε
def AuxNs2594 {I : Type} {𝒰 : Ultrafilter I} {M : I → aux_sym_3844.{0} K} {N : aux_sym_3844.{0} K} (U : aux_sym_3844.AuxNs398 𝒰 M N)
    (x : ∀ i, (M i).F) (y : N.F) : Prop :=
  ∀ A : ℝ → (AuxStruct26.aux_decl_151 fun i => (M i).toAuxStruct26).Sub Unit,
    (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
    ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.hom.app Unit (A b)
end aux_sym_10033
end aux_sym_4249
