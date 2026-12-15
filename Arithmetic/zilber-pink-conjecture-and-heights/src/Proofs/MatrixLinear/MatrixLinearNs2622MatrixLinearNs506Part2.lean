module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs2622
open CoreArithmeticNs170
universe u
variable {R : Type} [CommRing R] {M N : CoreArithmeticNs170.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

def MatrixLinearNs506 (Γ : M.Sub (Unit ⊕ Unit)) (f : M.W →ₗ[R] M.W) : Prop :=
  ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ()))

theorem MatrixLinearNs506.matrix_linear_eq_lem_106 {Γ Δ : M.Sub (Unit ⊕ Unit)} {f} (h : MatrixLinearNs506 Γ f) (h' : MatrixLinearNs506 Δ f) :
    Γ = Δ :=
  Sub.ext fun x => (h x).trans (h' x).symm

theorem MatrixLinearNs506.matrix_linear_eq_lem_18 {Γ : M.Sub (Unit ⊕ Unit)} {f g} (h : MatrixLinearNs506 Γ f) (h' : MatrixLinearNs506 Γ g) :
    f = g :=
  LinearMap.ext fun w => (h' (Sum.elim (fun _ => w) fun _ => f w)).1 ((h _).2 rfl)

theorem MatrixLinearNs506.matrix_linear_eq_lem_60 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : MatrixLinearNs506 Γ f) :
    Γ.map (IsCoreArithmeticExistsPred526 R Sum.inl) = ⊤ :=
  Sub.ext fun x => iff_of_true
    (Sub.matrix_linear_iff_lem_948.2 ⟨Sum.elim x fun _ => f (x ()), (h _).2 rfl, rfl⟩) (by simp)

theorem MatrixLinearNs506.matrix_linear_eq_lem_138 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : MatrixLinearNs506 Γ f) :
    Γ ⊓ Sub.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inl) ⊥ = ⊥ := by
  refine Sub.ext fun x => ?_
  simp only [Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, Sub.matrix_linear_iff_lem_450, Sub.matrix_eq_lem_10, Submodule.mem_bot,
    h x]
  refine ⟨fun ⟨h1, h0⟩ => funext fun u => ?_, fun hx => by simp [hx]⟩
  have : x (.inl ()) = 0 := congrFun h0 ()
  rcases u with ⟨⟩ | ⟨⟩ <;> simp [h1, this]

theorem matrix_linear_exists_lem_1492 {Γ : M.Sub (Unit ⊕ Unit)} (total : Γ.map (IsCoreArithmeticExistsPred526 R Sum.inl) = ⊤)
    (single : Γ ⊓ Sub.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inl) ⊥ = ⊥) : ∃ f, MatrixLinearNs506 Γ f := by
  let π : Γ.1 →ₗ[R] M.W := (LinearMap.proj (.inl ())).comp Γ.1.subtype
  have inj : Function.Injective π := by
    refine (injective_iff_map_eq_zero π).2 fun x hx => Subtype.ext ?_
    have : (x : Unit ⊕ Unit → M.W) ∈ (Γ ⊓ Sub.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inl) ⊥).1 := by
      simp [funext_iff]
      exact fun _ => hx
    simpa [single] using this
  have surj : Function.Surjective π := fun w => by
    obtain ⟨x, hx, hxw⟩ :=
      Sub.matrix_linear_iff_lem_948.1 (by simp [total] : (fun _ => w) ∈ (Γ.map (IsCoreArithmeticExistsPred526 R Sum.inl)).1)
    exact ⟨⟨x, hx⟩, congrFun hxw ()⟩
  let e := LinearEquiv.ofBijective π ⟨inj, surj⟩
  refine ⟨(LinearMap.proj (.inr ())).comp (Γ.1.subtype.comp e.symm.toLinearMap),
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have he : e.symm (x (.inl ())) = ⟨x, hx⟩ := e.symm_apply_eq.2 rfl
    simp [he]
  · convert (e.symm (x (.inl ()))).2 using 1
    ext (⟨⟩ | ⟨⟩)
    exacts [(e.apply_symm_apply _).symm, hx]

theorem MatrixLinearNs506.matrix_linear_exists_lem_20 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : MatrixLinearNs506 Γ f) (φ : M.Hom N) :
    ∃ g, MatrixLinearNs506 (φ.app _ Γ) g := by
  refine matrix_linear_exists_lem_1492 ?_ ?_
  · rw [← φ.core_arithmetic_eq_lem_4674, h.matrix_linear_eq_lem_60, Hom.matrix_linear_eq_lem_13016]
  · rw [show (⊥ : N.Sub Unit) = φ.app Unit ⊥ from (Hom.matrix_linear_eq_lem_9968 φ).symm, ← φ.matrix_fld_26,
      ← Hom.matrix_linear_eq_lem_1646, h.matrix_linear_eq_lem_138, Hom.matrix_linear_eq_lem_9968]

def mvpoly_poly_eq_lem_28 (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) : M.Sub μ :=
  Γ.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (Sum.elim (fun _ => a) fun _ => b))

theorem MatrixLinearNs506.matrix_linear_iff_lem_22 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : MatrixLinearNs506 Γ f) {a b : μ} {x} :
    x ∈ (mvpoly_poly_eq_lem_28 Γ a b).1 ↔ x b = f (x a) := by
  unfold mvpoly_poly_eq_lem_28
  exact Sub.matrix_linear_iff_lem_450.trans (h _)

theorem matrix_linear_eq_lem_8140 (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) :
    φ.app μ (mvpoly_poly_eq_lem_28 Γ a b) = mvpoly_poly_eq_lem_28 (φ.app _ Γ) a b :=
  φ.matrix_fld_26 _ _

def matrixLinearDef_812 (M : CoreArithmeticNs170.{u} R) (r : R) : M.Sub (Unit ⊕ Unit) :=
  Sub.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inr - r • IsCoreArithmeticExistsPred526 R Sum.inl) (⊥ : M.Sub Unit)

theorem submodule_eq_lem_422 (r : R) : MatrixLinearNs506 (matrixLinearDef_812 M r) (algebraMap R (Module.End R M.W) r) := by
  intro x
  rw [matrixLinearDef_812, Sub.matrix_linear_iff_of_matrix_lem, Sub.matrix_eq_lem_10, Submodule.mem_bot, matrix_eq_lem_788, convex_measure_eq_lem_5700, matrix_linear_eq_lem_7196,
    matrix_linear_eq_lem_7196, sub_eq_zero, funext_iff, Module.algebraMap_end_apply]
  exact ⟨fun h => h (), fun h u => by cases u; exact h⟩

theorem matrix_linear_eq_lem_13758 (φ : M.Hom N) (r : R) : φ.app _ (matrixLinearDef_812 M r) = matrixLinearDef_812 N r := by
  unfold matrixLinearDef_812
  rw [φ.matrix_fld_26, Hom.matrix_linear_eq_lem_9968]

def matrixLinearDef_652 (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (mvpoly_poly_eq_lem_28 Δ (0 : Fin 3) 1 ⊓ mvpoly_poly_eq_lem_28 Γ 1 2).map (IsCoreArithmeticExistsPred526 R (Sum.elim (fun _ => 0) fun _ => 2))

theorem MatrixLinearNs506.mul {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : MatrixLinearNs506 Γ f)
    (hg : MatrixLinearNs506 Δ g) : MatrixLinearNs506 (matrixLinearDef_652 Γ Δ) (f * g) := by
  intro x
  simp only [matrixLinearDef_652, Sub.matrix_linear_iff_lem_948, Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, hg.matrix_linear_iff_lem_22, hf.matrix_linear_iff_lem_22]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    simp [h1, h2]
  · refine fun hx => ⟨![x (.inl ()), g (x (.inl ())), x (.inr ())], by simp [hx], ?_⟩
    ext (⟨⟩ | ⟨⟩) <;> simp

theorem matrix_linear_eq_lem_12808 (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (matrixLinearDef_652 Γ Δ) = matrixLinearDef_652 (φ.app _ Γ) (φ.app _ Δ) := by
  unfold matrixLinearDef_652
  rw [φ.core_arithmetic_eq_lem_4674, Hom.matrix_linear_eq_lem_1646, matrix_linear_eq_lem_8140, matrix_linear_eq_lem_8140]

def matrixDef_684 (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (mvpoly_poly_eq_lem_28 Γ (0 : Fin 3) 1 ⊓ mvpoly_poly_eq_lem_28 Δ 0 2).map
    (Matrix.fromRows (IsCoreArithmeticExistsPred526 R fun _ => 0) (IsCoreArithmeticExistsPred526 R (fun _ => 1) + IsCoreArithmeticExistsPred526 R fun _ => 2))

theorem MatrixLinearNs506.add {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : MatrixLinearNs506 Γ f)
    (hg : MatrixLinearNs506 Δ g) : MatrixLinearNs506 (matrixDef_684 Γ Δ) (f + g) := by
  intro x
  simp only [matrixDef_684, Sub.polynomial_rings_iff_lem_6, Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, hf.matrix_linear_iff_lem_22, hg.matrix_linear_iff_lem_22]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    simp [matrix_eq_lem_2080, matrix_eq_zero_lem_80, h1, h2]
  · refine fun hx => ⟨![x (.inl ()), f (x (.inl ())), g (x (.inl ()))], by simp, ?_⟩
    ext (⟨⟩ | ⟨⟩) <;> simp [matrix_eq_lem_2080, matrix_eq_zero_lem_80, hx]

theorem matrix_linear_eq_lem_12786 (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (matrixDef_684 Γ Δ) = matrixDef_684 (φ.app _ Γ) (φ.app _ Δ) := by
  unfold matrixDef_684
  rw [φ.core_arithmetic_eq_lem_4674, Hom.matrix_linear_eq_lem_1646, matrix_linear_eq_lem_8140, matrix_linear_eq_lem_8140]

def matrixLinearDef_1374 (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) : M.Sub κ :=
  (G ⊓ A.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inl)).map (IsCoreArithmeticExistsPred526 R Sum.inr)
def IsMatrixLinearIffPred102 (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) : M.Sub ι :=
  (G ⊓ B.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inr)).map (IsCoreArithmeticExistsPred526 R Sum.inl)

section
variable {G : M.Sub (ι ⊕ κ)} {F : (ι → M.W) →ₗ[R] (κ → M.W)}
  (hG : ∀ x, x ∈ G.1 ↔ (fun k => x (.inr k)) = F fun i => x (.inl i))
include hG

theorem submodule_eq_lem_128 (A : M.Sub ι) : (matrixLinearDef_1374 G A).1 = A.1.map F := by
  ext y
  simp only [matrixLinearDef_1374, Sub.matrix_linear_iff_lem_948, Submodule.mem_map, Sub.matrix_linear_eq_lem_22, Submodule.mem_inf,
    Sub.matrix_linear_iff_lem_450]
  constructor
  · rintro ⟨x, ⟨hx, hA⟩, rfl⟩
    exact ⟨_, hA, ((hG x).1 hx).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Sum.elim a (F a), ⟨(hG _).2 rfl, ha⟩, rfl⟩

theorem submodule_eq_lem_146 (B : M.Sub κ) : (IsMatrixLinearIffPred102 G B).1 = B.1.comap F := by
  ext x
  simp only [IsMatrixLinearIffPred102, Sub.matrix_linear_iff_lem_948, Submodule.mem_comap, Sub.matrix_linear_eq_lem_22, Submodule.mem_inf,
    Sub.matrix_linear_iff_lem_450]
  constructor
  · rintro ⟨z, ⟨hz, hB⟩, rfl⟩
    exact (hG z).1 hz ▸ hB
  · exact fun hx => ⟨Sum.elim x (F x), ⟨(hG _).2 rfl, hx⟩, rfl⟩
end

theorem matrix_linear_eq_lem_12684 (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) :
    φ.app κ (matrixLinearDef_1374 G A) = matrixLinearDef_1374 (φ.app _ G) (φ.app ι A) := by
  unfold matrixLinearDef_1374
  rw [φ.core_arithmetic_eq_lem_4674, Hom.matrix_linear_eq_lem_1646, φ.matrix_fld_26]

theorem matrix_linear_eq_lem_9090 (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) :
    φ.app ι (IsMatrixLinearIffPred102 G B) = IsMatrixLinearIffPred102 (φ.app _ G) (φ.app κ B) := by
  unfold IsMatrixLinearIffPred102
  rw [φ.core_arithmetic_eq_lem_4674, Hom.matrix_linear_eq_lem_1646, φ.matrix_fld_26]

def IsMatrixLinearIffPred76 (ι : Type) [Fintype ι] (Γ : M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ ι) :=
  Finset.univ.inf fun i => mvpoly_poly_eq_lem_28 Γ (.inl i) (.inr i)

theorem MatrixLinearNs506.matrix_linear_iff_lem_1180 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : MatrixLinearNs506 Γ f) (x) :
    x ∈ (IsMatrixLinearIffPred76 ι Γ).1 ↔ (fun i => x (.inr i)) = f.compLeft ι fun i => x (.inl i) := by
  rw [IsMatrixLinearIffPred76, Sub.matrix_eq_lem_854, Submodule.mem_finsetInf, funext_iff]
  simp only [Finset.mem_univ, true_implies, h.matrix_linear_iff_lem_22]
  rfl

theorem matrix_linear_eq_lem_3802 (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (IsMatrixLinearIffPred76 ι Γ) = IsMatrixLinearIffPred76 ι (φ.app _ Γ) := by
  unfold IsMatrixLinearIffPred76
  rw [Hom.matrix_linear_le_lem_2032]
  simp only [matrix_linear_eq_lem_8140]

def IsMatrixSumIffPred (Γ : κ → ι → M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ κ) :=
  (Finset.univ.inf fun p : κ × ι => mvpoly_poly_eq_lem_28 (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).map
    (Matrix.fromRows (IsCoreArithmeticExistsPred526 R Sum.inl) (Matrix.fromCols 0 (IsCoreArithmeticExistsPred526 R Prod.fst).transpose))

private theorem sum_eq_lem_1646 (w : κ × ι → M.W) (k : κ) :
    arithmeticAction M.W (IsCoreArithmeticExistsPred526 R (Prod.fst : κ × ι → κ)).transpose w k = ∑ i, w (k, i) := by
  classical
  simp [matrix_sum_iff_lem_12, Fintype.sum_prod_type_right, Matrix.transpose_apply, IsCoreArithmeticExistsPred526]

theorem sum_iff_lem_96 {Γ : κ → ι → M.Sub (Unit ⊕ Unit)} {f : κ → ι → M.W →ₗ[R] M.W}
    (h : ∀ k i, MatrixLinearNs506 (Γ k i) (f k i)) (x) :
    x ∈ (IsMatrixSumIffPred Γ).1 ↔ ∀ k, x (.inr k) = ∑ i, f k i (x (.inl i)) := by
  have hmem : ∀ z : ι ⊕ κ × ι → M.W, z ∈ (Finset.univ.inf fun p : κ × ι =>
      mvpoly_poly_eq_lem_28 (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).1 ↔
      ∀ p : κ × ι, z (.inr p) = f p.1 p.2 (z (.inl p.2)) := by
    intro z
    simp only [Sub.matrix_eq_lem_854, Submodule.mem_finsetInf, Finset.mem_univ, true_implies]
    exact forall_congr' fun p => (h p.1 p.2).matrix_linear_iff_lem_22
  have hact : ∀ z : ι ⊕ κ × ι → M.W, arithmeticAction M.W (Matrix.fromRows (IsCoreArithmeticExistsPred526 R Sum.inl)
      (Matrix.fromCols 0 (IsCoreArithmeticExistsPred526 R Prod.fst).transpose)) z =
      Sum.elim (fun i => z (.inl i)) fun k => ∑ i, z (.inr (k, i)) := by
    intro z
    rw [matrix_eq_lem_2080, matrix_eq_lem_122, matrix_linear_eq_lem_7196, matrix_eq_zero_lem_84, zero_add]
    congr 1
    funext k
    exact sum_eq_lem_1646 _ k
  rw [IsMatrixSumIffPred, Sub.polynomial_rings_iff_lem_6]
  simp only [hmem, hact]
  constructor
  · rintro ⟨z, hz, rfl⟩ k
    simp [hz]
  · intro hx
    refine ⟨Sum.elim (fun i => x (.inl i)) fun p => f p.1 p.2 (x (.inl p.2)), fun p => rfl, ?_⟩
    ext (i | k)
    · rfl
    · simp [hx k]

theorem matrix_linear_iff_lem_506 {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ (Γ : M.Sub (Unit ⊕ Unit)) (e : M.W →ₗ[R] M.W),
    MatrixLinearNs506 Γ e ∧ ∀ w v, v = e w ↔ (fun _ => v) ∈ A.1 ∧ (fun _ => w - v) ∈ B.1 := by
  let Γ : M.Sub (Unit ⊕ Unit) :=
    A.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inr) ⊓ B.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inl - IsCoreArithmeticExistsPred526 R Sum.inr)
  have mem : ∀ x, x ∈ Γ.1 ↔ x ∘ Sum.inr ∈ A.1 ∧ x ∘ Sum.inl - x ∘ Sum.inr ∈ B.1 := fun x => by
    simp only [Γ, Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, Sub.matrix_linear_iff_of_matrix_lem, matrix_eq_lem_788, matrix_linear_eq_lem_7196]
  have hinf : A.1 ⊓ B.1 = ⊥ := by rw [← Sub.matrix_linear_eq_lem_22, h.inf_eq_bot, Sub.matrix_eq_lem_10]
  have hsup : A.1 ⊔ B.1 = ⊤ := by rw [← Sub.matrix_linear_eq_lem_200, h.sup_eq_top, Sub.matrix_linear_eq_lem_212]
  have total : Γ.map (IsCoreArithmeticExistsPred526 R Sum.inl) = ⊤ := by
    refine Sub.ext fun w => iff_of_true ?_ (by simp)
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : w ∈ A.1 ⊔ B.1)
    exact Sub.matrix_linear_iff_lem_948.2 ⟨Sum.elim (a + b) a, (mem _).2 ⟨ha, by simpa using hb⟩, rfl⟩
  have single : Γ ⊓ Sub.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inl) ⊥ = ⊥ := by
    refine Sub.ext fun x => ?_
    simp only [Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, Sub.matrix_linear_iff_lem_450, mem, Sub.matrix_eq_lem_10,
      Submodule.mem_bot]
    refine ⟨fun ⟨⟨ha, hb⟩, h0⟩ => ?_, fun hx => by simp [hx]⟩
    rw [h0, zero_sub, neg_mem_iff] at hb
    have h2 : x ∘ Sum.inr ∈ A.1 ⊓ B.1 := ⟨ha, hb⟩
    rw [hinf, Submodule.mem_bot] at h2
    ext (⟨⟩ | ⟨⟩)
    exacts [congrFun h0 (), congrFun h2 ()]
  obtain ⟨e, he⟩ := matrix_linear_exists_lem_1492 total single
  exact ⟨Γ, e, he, fun w v => (he (Sum.elim (fun _ => w) fun _ => v)).symm.trans (mem _)⟩

end PlacedTensorLiouville.MatrixLinearNs2622
