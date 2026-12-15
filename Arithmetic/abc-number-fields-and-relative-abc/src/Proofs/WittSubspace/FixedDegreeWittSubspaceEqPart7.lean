import Proofs.WittSubspace.FixedDegreeDefsCoreArithmetic724Part2
import Proofs.WittSubspace.FixedDegreeFinrank14Part2
import Proofs.MatrixLinear.FixedDegreeWittSubspaceLe
import Proofs.WittSubspace.FixedDegreeZeroLeOnePart2
import Proofs.MatrixLinear.FixedDegreeBoxFinrankLe40
import Proofs.WittSubspace.FixedDegreeSumLeFinPart3
import Proofs.WittSubspace.FixedDegreeDetEqMatrixPart2

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Matrix
open scoped Classical

namespace WittSubspaceNs288

theorem witt_subspace_eq_lem_378 {G G' : Type*} [AddGroup G] [AddGroup G'] (H K : AddSubgroup G)
    (H' K' : AddSubgroup G') :
    (H.prod H').relIndex (K.prod K') = H.relIndex K * H'.relIndex K' := by
  let f : (K.prod K') →+ K × K' :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun p => ⟨⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩, rfl⟩
  have hc : (H.prod H').addSubgroupOf (K.prod K') =
      ((H.addSubgroupOf K).prod (H'.addSubgroupOf K')).comap f := by
    ext x
    simp [f, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_prod]
  rw [AddSubgroup.relIndex, AddSubgroup.relIndex, AddSubgroup.relIndex, hc,
    AddSubgroup.index_comap_of_surjective _ hf, AddSubgroup.index_prod]

def wittSubspaceDef_200 (F : Type) [Field F] (n : ℕ) : (Fin (n + 1) → F) ≃+ (Fin 1 → F) × (Fin n → F) where
  toFun a := (fun _ => a 0, Fin.tail a)
  invFun p := Fin.cons (p.1 0) p.2
  left_inv a := Fin.cons_self_tail a
  right_inv p := by
    ext i
    · simp [Subsingleton.elim i 0]
    · simp
  map_add' _ _ := rfl

variable {F : Type} [Field F] {n : ℕ}

theorem witt_subspace_eq_of_matrix_lem_38 (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F) :
    (matrixMatrixDef_38 d B *ᵥ a) 0 = d * a 0 := by
  simp [matrixMatrixDef_38, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem witt_subspace_eq_of_matrix_lem_26 (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F)
    (i : Fin n) : (matrixMatrixDef_38 d B *ᵥ a) i.succ = (B *ᵥ Fin.tail a) i := by
  simp [matrixMatrixDef_38, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail]

variable [NumberField F]

theorem witt_subspace_eq_of_fin_place_lem_14 (w : FinitePlace F) :
    finPlaceDef_6 (n + 1) w = ((finPlaceDef_6 1 w).prod (finPlaceDef_6 n w)).comap (wittSubspaceDef_200 F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w (a k) ≤ 1) ↔ (∀ _ : Fin 1, w (a 0) ≤ 1) ∧ ∀ k, w (Fin.tail a k) ≤ 1
  simp [Fin.forall_fin_succ, Fin.tail]

theorem witt_subspace_eq_of_fin_place_matrix_lem_2 (w : FinitePlace F) (d : F)
    (B : Matrix (Fin n) (Fin n) F) :
    finPlaceMatrixFinPlaceDef w (matrixMatrixDef_38 d B) =
      ((finPlaceMatrixFinPlaceDef w !![d]).prod (finPlaceMatrixFinPlaceDef w B)).comap (wittSubspaceDef_200 F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w ((matrixMatrixDef_38 d B *ᵥ a) k) ≤ 1) ↔
    (∀ k, w ((!![d] *ᵥ fun _ : Fin 1 => a 0) k) ≤ 1) ∧ ∀ k, w ((B *ᵥ Fin.tail a) k) ≤ 1
  simp only [Fin.forall_fin_succ, witt_subspace_eq_of_matrix_lem_38, witt_subspace_eq_of_matrix_lem_26]
  simp [Matrix.mulVec, dotProduct]

end WittSubspaceNs288

theorem witt_subspace_eq_lem_468 : WittSubspaceNs288 := by
  intro F _ _ n w d B
  unfold infPlaceInfPlaceDef
  change (finPlaceDef_6 (n + 1) w).relIndex (finPlaceMatrixFinPlaceDef w (matrixMatrixDef_38 d B)) =
    (finPlaceDef_6 1 w).relIndex (finPlaceMatrixFinPlaceDef w !![d]) * (finPlaceDef_6 n w).relIndex (finPlaceMatrixFinPlaceDef w B)
  rw [WittSubspaceNs288.witt_subspace_eq_of_fin_place_lem_14, WittSubspaceNs288.witt_subspace_eq_of_fin_place_matrix_lem_2,
    AddSubgroup.comap_equiv_eq_map_symm, AddSubgroup.comap_equiv_eq_map_symm,
    AddSubgroup.relIndex_map_map_of_injective _ _ (WittSubspaceNs288.wittSubspaceDef_200 F n).symm.injective,
    WittSubspaceNs288.witt_subspace_eq_lem_378]

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Matrix
open scoped Classical

namespace WittSubspaceNs638

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {n : ℕ}

theorem witt_subspace_le_of_matrix_lem_4 {A B : Matrix (Fin n) (Fin n) F} (hA : ∀ i k, w (A i k) ≤ 1)
    (hB : ∀ i k, w (B i k) ≤ 1) (i k : Fin n) : w ((A * B) i k) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ (fun x => w x ≤ 1)
    (fun a b ha hb => (FinitePlace.add_le w a b).trans (max_le ha hb)) (by simp) fun j _ => ?_
  rw [map_mul]
  exact (mul_le_mul (hA i j) (hB j k) (apply_nonneg w _) zero_le_one).trans_eq (one_mul 1)

theorem witt_subspace_prop_of_matrix_lem_22 {U V : Matrix (Fin n) (Fin n) F} (hU : IsMatrixDetFinPlaceLePred w U)
    (hV : IsMatrixDetFinPlaceLePred w V) : IsMatrixDetFinPlaceLePred w (U * V) :=
  ⟨witt_subspace_le_of_matrix_lem_4 w hU.1 hV.1, by rw [det_mul, map_mul, hU.2, hV.2, one_mul]⟩

theorem matrix_prop_lem_62 (σ : Equiv.Perm (Fin n)) :
    IsMatrixDetFinPlaceLePred w (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, ?_⟩
  · rw [PEquiv.toMatrix_apply]
    split_ifs <;> simp
  · have h := det_permutation (R := F) σ
    simp only [Equiv.Perm.permMatrix] at h
    rw [h]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

def matrixDef_476 (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then c i else 0

def IsMatrixEqZeroPred2 (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if i = 0 then c j else 0

theorem witt_subspace_prop_lem_1036 (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    IsMatrixDetFinPlaceLePred w (matrixDef_476 c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [matrixDef_476, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isLowerTriangular]
    · simp [matrixDef_476]
    · intro i j hij
      have hij' : i < j := hij
      have hj : j ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [matrixDef_476, hij'.ne, hj]

theorem witt_subspace_prop_lem_60 (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    IsMatrixDetFinPlaceLePred w (IsMatrixEqZeroPred2 c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [IsMatrixEqZeroPred2, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isUpperTriangular]
    · simp [IsMatrixEqZeroPred2]
    · intro i j hij
      have hij' : j < i := hij
      have hi : i ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [IsMatrixEqZeroPred2, hij'.ne', hi]

theorem matrix_le_lem_188 : IsMatrixDetFinPlaceLePred w (1 : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, by simp⟩
  rw [one_apply]
  split_ifs <;> simp

theorem witt_subspace_le_lem_1072 {a b p : F} (ha : w a ≤ 1) (hb : w b ≤ w p) :
    w (a * b / p) ≤ 1 := by
  rw [mul_div_assoc, map_mul, map_div₀]
  exact (mul_le_mul ha (div_le_one_of_le₀ hb (apply_nonneg w _)) (by positivity)
    zero_le_one).trans_eq (one_mul 1)

omit [NumberField F] in
theorem matrix_eq_lem_2116 (C : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hp : C 0 0 ≠ 0) :
    matrixDef_476 (fun i => -(C i 0 / C 0 0)) * C * IsMatrixEqZeroPred2 (fun k => -(C 0 k / C 0 0)) =
      matrixMatrixDef_38 (C 0 0)
        (Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0) := by
  have h0 : ∀ j : Fin n, ((0 : Fin (n + 1)) = j.succ) ↔ False :=
    fun j => ⟨fun h => Fin.succ_ne_zero j h.symm, False.elim⟩
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, matrixDef_476, IsMatrixEqZeroPred2, matrixMatrixDef_38,
      Fin.succ_ne_zero, h0] <;>
    field_simp <;> ring

end WittSubspaceNs638

open WittSubspaceNs638 in
theorem witt_subspace_eq_lem_1156 : WittSubspaceNs638 := by
  intro F _ _ n w B hB
  obtain ⟨⟨i₀, k₀⟩, hmax⟩ :=
    Finite.exists_max fun x : Fin (n + 1) × Fin (n + 1) => w (B x.1 x.2)
  by_cases hz : B i₀ k₀ = 0
  · have hB0 : ∀ i k, B i k = 0 := fun i k => by
      by_contra h
      have := (hmax (i, k)).trans_eq (by simp [hz] : w (B i₀ k₀) = 0)
      exact absurd (FinitePlace.pos_iff.2 h) (not_lt.2 this)
    refine ⟨1, 1, 0, 0, matrix_le_lem_188 w, matrix_le_lem_188 w, ?_, fun _ _ => by simp⟩
    ext i k
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
      simp [matrixMatrixDef_38, hB0]
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
  set τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k₀
  set C := σ.toPEquiv.toMatrix * B * τ.toPEquiv.toMatrix with h_step_hyp_33144
  have hC : ∀ i k, C i k = B (σ i) (τ k) := fun i k => by
    simp [h_step_hyp_33144, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, τ]
  have val_fld_5594 : C 0 0 = B i₀ k₀ := by simp [hC, σ, τ]
  have h_step_hyp_22746 : ∀ i k, w (C i k) ≤ w (C 0 0) := fun i k => by
    rw [hC, val_fld_5594]; exact hmax (σ i, τ k)
  have h_mem_hyp_2558 : ∀ i k, w (C i k) ≤ 1 := fun i k => by rw [hC]; exact hB _ _
  have hp : C 0 0 ≠ 0 := val_fld_5594 ▸ hz
  have hquot : ∀ i k, w (-(C i k / C 0 0)) ≤ 1 := fun i k => by
    rw [map_neg_eq_map, map_div₀]
    exact div_le_one_of_le₀ (h_step_hyp_22746 i k) (apply_nonneg w _)
  refine ⟨matrixDef_476 (fun i => -(C i 0 / C 0 0)) * σ.toPEquiv.toMatrix,
    τ.toPEquiv.toMatrix * IsMatrixEqZeroPred2 (fun k => -(C 0 k / C 0 0)), C 0 0,
    Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0,
    witt_subspace_prop_of_matrix_lem_22 w (witt_subspace_prop_lem_1036 w _ fun i => hquot i 0) (matrix_prop_lem_62 w σ),
    witt_subspace_prop_of_matrix_lem_22 w (matrix_prop_lem_62 w τ) (witt_subspace_prop_lem_60 w _ fun k => hquot 0 k), ?_,
    fun i k => ?_⟩
  · rw [← matrix_eq_lem_2116 C hp, h_step_hyp_33144]
    simp only [Matrix.mul_assoc]
  · rw [of_apply, sub_eq_add_neg]
    refine (FinitePlace.add_le w _ _).trans (max_le (h_mem_hyp_2558 _ _) ?_)
    rw [map_neg_eq_map]
    exact witt_subspace_le_lem_1072 w (h_mem_hyp_2558 _ _) (h_step_hyp_22746 _ _)

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Matrix
open scoped Classical

namespace WittSubspaceNs500

variable {F ι : Type} [Field F] {n : ℕ}

theorem sum_le_of_fin_place_lem_18 [NumberField F] (w : FinitePlace F) (c b : Fin n → F) (hc : ∀ r, w (c r) ≤ 1)
    (hb : ∀ r, w (b r) ≤ 1) : w (∑ r, c r * b r) ≤ 1 := by
  refine Finset.sum_induction _ (fun x => w x ≤ 1) (fun x y hx hy => ?_) (by simp) ?_
  · exact (FinitePlace.add_le w x y).trans (max_le hx hy)
  · intro r _
    rw [map_mul]
    simpa using mul_le_mul (hc r) (hb r) (by positivity) zero_le_one

theorem sum_eq_of_matrix_lem (N : Matrix ι (Fin n) F) (τ : Fin n → ι) (l : ι) (c : Fin n → F)
    (hc : ∀ k, N l k = ∑ r, c r * N (τ r) k) (a : Fin n → F) :
    (N *ᵥ a) l = ∑ r, c r * (N.submatrix τ id *ᵥ a) r := by
  simp only [mulVec, dotProduct, submatrix_apply, id, hc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring

end WittSubspaceNs500

open WittSubspaceNs500 in
theorem inj_eq_lem_160 : WittSubspaceNs500 := by
  intro hInj h_step_hyp_48164 F ι _ _ _ _ n M Φ w hM diff_det_eq_of_matrix_lem_6 hint
  have hN : Function.Injective (Φ w * M).mulVec := by
    intro a b hab
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hab
    exact hM ((mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (Ne.isUnit diff_det_eq_of_matrix_lem_6))) hab)
  obtain ⟨τ, hτ, hmax, hrows⟩ := h_step_hyp_48164 F ι w.1 n (Φ w * M) (hInj F ι n _ hN)
  refine ⟨τ, hτ, hmax, ?_⟩
  ext a
  simp only [finPlaceMatrixDef, Finset.mem_singleton, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun r => h1 w rfl (τ r), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    intro v core_arithmetic_eq_lem_15176 l
    rw [core_arithmetic_eq_lem_15176]
    obtain ⟨c, hc, polynomial_rings_eq_lem_148⟩ := hrows l
    rw [sum_eq_of_matrix_lem _ τ l c polynomial_rings_eq_lem_148 a]
    exact sum_le_of_fin_place_lem_18 w c _ hc h1

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Matrix

theorem witt_subspace_eq_lem_232 : IsWittSubspaceEqPred334 := by
  intro h_eq_hyp_2986 h_step_hyp_23044 F ι _ _ _ _ n M Φ G w o hG hinj diff_det_eq_of_matrix_lem_6 hint hbound
  obtain ⟨τ, hτ, -, h_closed_hyp_32⟩ := h_eq_hyp_2986 F ι n M Φ w hinj diff_det_eq_of_matrix_lem_6 hint
  have h_inj_hyp_66 := h_step_hyp_23044 F n ((Φ w * M).submatrix τ id) w G (hG.trans h_closed_hyp_32) hτ
    (fun i k => hint (τ i) k)
  have hpos : 0 < w ((Φ w * M).submatrix τ id).det := FinitePlace.pos_iff.mpr hτ
  calc Real.exp (-o) = (Real.exp o)⁻¹ := Real.exp_neg o
    _ ≤ (w ((Φ w * M).submatrix τ id).det)⁻¹ := inv_anti₀ hpos (hbound τ)
    _ ≤ _ := h_inj_hyp_66

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Matrix WittSubspaceNs328

namespace WittSubspaceNs456

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}

omit [Fintype ι] in
theorem witt_subspace_le_of_fin_place_matrix_lem_2 (w : FinitePlace F) (A : Matrix ι (Fin n) F) (a : Fin n → F)
    (hA : ∀ l k, w (A l k) ≤ 1) (ha : ∀ k, w (a k) ≤ 1) (l : ι) : w ((A *ᵥ a) l) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine sum_le_of_fin_place_lem_10 w _ _ fun k _ => ?_
  rw [map_mul]
  simpa using mul_le_mul (hA l k) (ha k) (apply_nonneg w _) zero_le_one

theorem core_arithmetic_ne_zero_lem_636 {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (h : ∀ k, Pi.single k 1 ∈ coreArithmeticDef_724 M Φ) (w : FinitePlace F) (l : ι) (k : Fin n) :
    w ((Φ w * M) l k) ≤ 1 := by
  have hk : ∀ (w : FinitePlace F) l, w (((Φ w * M) *ᵥ Pi.single k 1) l) ≤ 1 := h k
  simpa [Matrix.mulVec_single_one] using hk w l

def absDef_490 (x : F) (hx : IsIntegral ℤ x) : 𝓞 F := ⟨x, (mem_integralClosure_iff ℤ F).2 hx⟩

omit [NumberField F] in
@[simp] theorem witt_subspace_ne_zero_lem_234 (x : F) (hx : IsIntegral ℤ x) : (absDef_490 x hx : F) = x := rfl

theorem witt_subspace_ne_zero_lem (G : AddSubgroup (Fin n → F)) (N : ℕ) (hN : 0 < N)
    (hG : ∀ a ∈ G, ∀ k, IsIntegral ℤ ((N : F) * a k)) :
    ((wittSubspaceDef_674 F n).addSubgroupOf G).index ≠ 0 := by
  let I : Ideal (𝓞 F) := Ideal.span {(N : 𝓞 F)}
  have hI : I ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hN.ne'
  have : Finite (𝓞 F ⧸ I) := I.finiteQuotientOfFreeOfNeBot hI
  let f : G →+ (Fin n → 𝓞 F ⧸ I) :=
    { toFun := fun a k => Ideal.Quotient.mk I (absDef_490 ((N : F) * a.1 k) (hG a.1 a.2 k))
      map_zero' := by
        funext k
        simp only [AddSubgroup.coe_zero, Pi.zero_apply, mul_zero]
        exact (Ideal.Quotient.mk I).map_zero
      map_add' := fun a b => by
        funext k
        refine (congrArg (Ideal.Quotient.mk I) ?_).trans (map_add _ _ _)
        exact RingOfIntegers.ext (by simp [mul_add]) }
  have det_exists_lem_30 : f.ker ≤ (wittSubspaceDef_674 F n).addSubgroupOf G := by
    intro a ha
    rw [AddSubgroup.mem_addSubgroupOf]
    intro k
    have hk := congr_fun ((AddMonoidHom.mem_ker).1 ha) k
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hk)
    have hc' : ((absDef_490 _ (hG a.1 a.2 k) : 𝓞 F) : F) = (((N : 𝓞 F) * c : 𝓞 F) : F) :=
      congrArg _ hc
    rw [witt_subspace_ne_zero_lem_234] at hc'
    push_cast at hc'
    have hN' : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
    rw [mul_left_cancel₀ hN' hc']
    exact RingOfIntegers.isIntegral_coe c
  have hf : f.ker.index ≠ 0 := by
    rw [AddSubgroup.index_ker]
    exact Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩
  exact ne_zero_of_dvd_ne_zero hf (AddSubgroup.index_dvd_of_le det_exists_lem_30)

end WittSubspaceNs456

open WittSubspaceNs456 in
theorem witt_subspace_eq_lem_920 : WittSubspaceNs456 := by
  intro F ι _ _ _ _ n M Φ S T G G' hst hunit hG hG'
  refine ⟨fun a ha => ?_, fun a ha => ?_, ?_⟩
  · have ha' : ∀ k, IsIntegral ℤ (a k) := ha
    rw [← SetLike.mem_coe, hG']
    refine ⟨fun w _ l => witt_subspace_le_of_fin_place_matrix_lem_2 w _ a (core_arithmetic_ne_zero_lem_636 hunit w) ?_ l,
      fun w _ k => matrix_linear_le_of_fin_place_lem_2 w (ha' k)⟩
    exact fun k => matrix_linear_le_of_fin_place_lem_2 w (ha' k)
  · rw [← SetLike.mem_coe, hG'] at ha
    rw [← SetLike.mem_coe, hG]
    intro w l
    by_cases hw : w ∈ T
    · exact ha.1 w hw l
    · exact witt_subspace_le_of_fin_place_matrix_lem_2 w _ a (core_arithmetic_ne_zero_lem_636 hunit w) (ha.2 w hw) l
  · obtain ⟨N, hN, hden⟩ := witt_subspace_eq_lem_70 F ι n M Φ S hst
    refine witt_subspace_ne_zero_lem G N hN fun a ha k => hden a ?_ k
    rw [← hG]
    exact ha

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Matrix
open scoped Classical

namespace WittSubspaceNs832
open WittSubspaceNs328
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem witt_subspace_iff_of_fin_place_matrix_lem (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) (a : Fin n → F) :
    a ∈ finPlaceMatrixFinPlaceDef w B ↔ ∀ k, w ((B *ᵥ a) k) ≤ 1 := Iff.rfl

theorem witt_subspace_le_of_fin_place_matrix_lem_2 (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F)
    (hB : ∀ i k, w (B i k) ≤ 1) (a : Fin n → F) (ha : ∀ k, w (a k) ≤ 1) (r : Fin n) :
    w ((B *ᵥ a) r) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine sum_le_of_fin_place_lem_10 w _ _ fun k _ => ?_
  rw [map_mul]
  calc w (B r k) * w (a k) ≤ 1 * 1 :=
        mul_le_mul (hB r k) (ha k) (AbsoluteValue.nonneg w.1 _) zero_le_one
    _ = 1 := one_mul 1

theorem witt_subspace_iff_lem_120 : IsWittSubspaceEqPred1522 := by
  intro hA h_ne_zero_hyp_538 F _ _ n B w G hG diff_det_eq_of_matrix_lem_6 hB
  have h_iff_hyp_46 : ∀ a, a ∈ G ↔ (∀ r, w ((B *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1 := by
    intro a; rw [← SetLike.mem_coe, hG]; rfl
  have hI : G ⊓ finPlaceDef_6 n w = wittSubspaceDef_674 F n := by
    ext a
    simp only [AddSubgroup.mem_inf, h_iff_hyp_46]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩ k
      refine witt_subspace_prop_of_fin_place_lem_8 fun v => ?_
      by_cases core_arithmetic_eq_lem_15176 : v = w
      · subst core_arithmetic_eq_lem_15176; exact h2 k
      · exact h1 v core_arithmetic_eq_lem_15176 k
    · intro ha
      have ha' : ∀ v : FinitePlace F, ∀ k, v (a k) ≤ 1 := fun v k => matrix_linear_le_of_fin_place_lem_2 v (ha k)
      exact ⟨⟨witt_subspace_le_of_fin_place_matrix_lem_2 w B hB a (ha' w), fun v _ k => ha' v k⟩, ha' w⟩
  have hS : G ⊔ finPlaceDef_6 n w = finPlaceMatrixFinPlaceDef w B := by
    apply le_antisymm
    · refine sup_le (fun a ha => ?_) (fun a ha => ?_)
      · exact ((h_iff_hyp_46 a).mp ha).1
      · exact witt_subspace_le_of_fin_place_matrix_lem_2 w B hB a ha
    · intro x hx
      choose a polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406 using fun k => hA F w (x k)
      have hxa : x - a ∈ finPlaceDef_6 n w := fun k => polynomial_rings_lt_lem_106 k
      have haG : a ∈ G := by
        refine (h_iff_hyp_46 a).mpr ⟨fun r => ?_, fun v core_arithmetic_eq_lem_15176 k => matrix_linear_eq_lem_2406 k v core_arithmetic_eq_lem_15176⟩
        have e : B *ᵥ a = B *ᵥ x - B *ᵥ (x - a) := by
          rw [Matrix.mulVec_sub]; abel
        rw [e, Pi.sub_apply, sub_eq_add_neg]
        exact (FinitePlace.add_le w _ _).trans (max_le ((witt_subspace_iff_of_fin_place_matrix_lem w B x).mp hx r)
          (by rw [map_neg_eq_map]; exact witt_subspace_le_of_fin_place_matrix_lem_2 w B hB _ hxa r))
      have : x = a + (x - a) := by abel
      rw [this]
      exact AddSubgroup.add_mem_sup haG hxa
  have hcard := h_ne_zero_hyp_538 F n w B diff_det_eq_of_matrix_lem_6 hB
  rw [← hcard, infPlaceInfPlaceDef]
  apply le_of_eq
  change ((finPlaceDef_6 n w).relIndex (finPlaceMatrixFinPlaceDef w B) : ℝ) = ((wittSubspaceDef_674 F n).relIndex G : ℝ)
  rw [← hS, AddSubgroup.relIndex_sup_right, ← hI, AddSubgroup.inf_relIndex_left]

end WittSubspaceNs832

theorem witt_subspace_eq_lem_1252 : WittSubspaceNs832 :=
  core_arithmetic_eq_lem_5742 inj_eq_lem_432
    (abs_eq_lem_254 witt_subspace_eq_lem_1282 matrix_linear_eq_lem_1516 core_arithmetic_eq_lem_18948 (matrix_linear_exists_lem_676 witt_subspace_eq_lem_2778)
      (witt_subspace_eq_lem_1964 witt_subspace_eq_lem_70 witt_subspace_eq_lem_2536 witt_subspace_eq_lem_920
        (core_arithmetic_prop_lem_2568 witt_subspace_eq_lem_914 witt_subspace_eq_lem_892 det_eq_lem_370 witt_subspace_eq_lem_468
          witt_subspace_eq_lem_1156 matrix_det_abs_eq_lem WittSubspaceNs832.witt_subspace_iff_lem_120 matrix_linear_eq_lem_1516
          core_arithmetic_eq_lem_18948 inj_eq_lem_160 witt_subspace_eq_lem_232)
        witt_subspace_iff_lem_74 witt_subspace_eq_lem_3068) core_arithmetic_eq_lem_16090)

end Arithmetic2.FixedDegree

end
