import Proofs.NumberField.NumberFieldPlaceMatrix57
import Proofs.Measure.MeasureNumberFieldPlace13
import Proofs.NumberField.NumberFieldPlaceMatrixLe58
import Proofs.NumberField.NumberFieldPlaceMatrixLe57
import Proofs.Convex.ConvexMeasureNumberFieldLe
import Proofs.NumberField.NumberFieldPlaceMatrixLe61
import Proofs.NumberField.NumberFieldPlaceMatrixEq21

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Matrix
open scoped Classical

namespace AuxNs1837

theorem prod_eq_lem_12 {G G' : Type*} [AddGroup G] [AddGroup G'] (H K : AddSubgroup G)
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

def auxDef_2267 (F : Type) [Field F] (n : ℕ) : (Fin (n + 1) → F) ≃+ (Fin 1 → F) × (Fin n → F) where
  toFun a := (fun _ => a 0, Fin.tail a)
  invFun p := Fin.cons (p.1 0) p.2
  left_inv a := Fin.cons_self_tail a
  right_inv p := by
    ext i
    · simp [Subsingleton.elim i 0]
    · simp
  map_add' _ _ := rfl

variable {F : Type} [Field F] {n : ℕ}

theorem eq_of_matrix_lem_238 (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F) :
    (matrixDef_28 d B *ᵥ a) 0 = d * a 0 := by
  simp [matrixDef_28, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem eq_of_matrix_lem_143 (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F)
    (i : Fin n) : (matrixDef_28 d B *ᵥ a) i.succ = (B *ᵥ Fin.tail a) i := by
  simp [matrixDef_28, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail]

variable [NumberField F]

theorem comap_prod_eq_of_place_lem (w : FinitePlace F) :
    placeDef_7 (n + 1) w = ((placeDef_7 1 w).prod (placeDef_7 n w)).comap (auxDef_2267 F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w (a k) ≤ 1) ↔ (∀ _ : Fin 1, w (a 0) ≤ 1) ∧ ∀ k, w (Fin.tail a k) ≤ 1
  simp [Fin.forall_fin_succ, Fin.tail]

theorem comap_prod_of_place_lem (w : FinitePlace F) (d : F)
    (B : Matrix (Fin n) (Fin n) F) :
    placeMatrixComapDef w (matrixDef_28 d B) =
      ((placeMatrixComapDef w !![d]).prod (placeMatrixComapDef w B)).comap (auxDef_2267 F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w ((matrixDef_28 d B *ᵥ a) k) ≤ 1) ↔
    (∀ k, w ((!![d] *ᵥ fun _ : Fin 1 => a 0) k) ≤ 1) ∧ ∀ k, w ((B *ᵥ Fin.tail a) k) ≤ 1
  simp only [Fin.forall_fin_succ, eq_of_matrix_lem_238, eq_of_matrix_lem_143]
  simp [Matrix.mulVec, dotProduct]

end AuxNs1837

theorem aux_lem_4749 : AuxNs1837 := by
  intro F _ _ n w d B
  unfold placeDef_12
  change (placeDef_7 (n + 1) w).relIndex (placeMatrixComapDef w (matrixDef_28 d B)) =
    (placeDef_7 1 w).relIndex (placeMatrixComapDef w !![d]) * (placeDef_7 n w).relIndex (placeMatrixComapDef w B)
  rw [AuxNs1837.comap_prod_eq_of_place_lem, AuxNs1837.comap_prod_of_place_lem,
    AddSubgroup.comap_equiv_eq_map_symm, AddSubgroup.comap_equiv_eq_map_symm,
    AddSubgroup.relIndex_map_map_of_injective _ _ (AuxNs1837.auxDef_2267 F n).symm.injective,
    AuxNs1837.prod_eq_lem_12]

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Matrix
open scoped Classical

namespace AuxNs3787

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {n : ℕ}

theorem le_of_matrix_lem_26 {A B : Matrix (Fin n) (Fin n) F} (hA : ∀ i k, w (A i k) ≤ 1)
    (hB : ∀ i k, w (B i k) ≤ 1) (i k : Fin n) : w ((A * B) i k) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ (fun x => w x ≤ 1)
    (fun a b ha hb => (FinitePlace.add_le w a b).trans (max_le ha hb)) (by simp) fun j _ => ?_
  rw [map_mul]
  exact (mul_le_mul (hA i j) (hB j k) (apply_nonneg w _) zero_le_one).trans_eq (one_mul 1)

theorem of_matrix_lem_178 {U V : Matrix (Fin n) (Fin n) F} (hU : placeMatrixDetDef_5 w U)
    (hV : placeMatrixDetDef_5 w V) : placeMatrixDetDef_5 w (U * V) :=
  ⟨le_of_matrix_lem_26 w hU.1 hV.1, by rw [det_mul, map_mul, hU.2, hV.2, one_mul]⟩

theorem matrix_lem_114 (σ : Equiv.Perm (Fin n)) :
    placeMatrixDetDef_5 w (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, ?_⟩
  · rw [PEquiv.toMatrix_apply]
    split_ifs <;> simp
  · have h := det_permutation (R := F) σ
    simp only [Equiv.Perm.permMatrix] at h
    rw [h]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

def matrixDef_180 (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then c i else 0

def auxDef_5909 (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if i = 0 then c j else 0

theorem aux_lem_33388 (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    placeMatrixDetDef_5 w (matrixDef_180 c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [matrixDef_180, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isLowerTriangular]
    · simp [matrixDef_180]
    · intro i j hij
      have hij' : i < j := hij
      have hj : j ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [matrixDef_180, hij'.ne, hj]

theorem aux_lem_1882 (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    placeMatrixDetDef_5 w (auxDef_5909 c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [auxDef_5909, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isUpperTriangular]
    · simp [auxDef_5909]
    · intro i j hij
      have hij' : j < i := hij
      have hi : i ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [auxDef_5909, hij'.ne', hi]

theorem matrix_lem_106 : placeMatrixDetDef_5 w (1 : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, by simp⟩
  rw [one_apply]
  split_ifs <;> simp

theorem aux_le_lem_8625 {a b p : F} (ha : w a ≤ 1) (hb : w b ≤ w p) :
    w (a * b / p) ≤ 1 := by
  rw [mul_div_assoc, map_mul, map_div₀]
  exact (mul_le_mul ha (div_le_one_of_le₀ hb (apply_nonneg w _)) (by positivity)
    zero_le_one).trans_eq (one_mul 1)

omit [NumberField F] in
theorem matrix_lem_99 (C : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hp : C 0 0 ≠ 0) :
    matrixDef_180 (fun i => -(C i 0 / C 0 0)) * C * auxDef_5909 (fun k => -(C 0 k / C 0 0)) =
      matrixDef_28 (C 0 0)
        (Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0) := by
  have h0 : ∀ j : Fin n, ((0 : Fin (n + 1)) = j.succ) ↔ False :=
    fun j => ⟨fun h => Fin.succ_ne_zero j h.symm, False.elim⟩
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, matrixDef_180, auxDef_5909, matrixDef_28,
      Fin.succ_ne_zero, h0] <;>
    field_simp <;> ring

end AuxNs3787

open AuxNs3787 in
theorem aux_lem_11195 : AuxNs3787 := by
  intro F _ _ n w B hB
  obtain ⟨⟨i₀, k₀⟩, hmax⟩ :=
    Finite.exists_max fun x : Fin (n + 1) × Fin (n + 1) => w (B x.1 x.2)
  by_cases hz : B i₀ k₀ = 0
  · have hB0 : ∀ i k, B i k = 0 := fun i k => by
      by_contra h
      have := (hmax (i, k)).trans_eq (by simp [hz] : w (B i₀ k₀) = 0)
      exact absurd (FinitePlace.pos_iff.2 h) (not_lt.2 this)
    refine ⟨1, 1, 0, 0, matrix_lem_106 w, matrix_lem_106 w, ?_, fun _ _ => by simp⟩
    ext i k
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
      simp [matrixDef_28, hB0]
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
  set τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k₀
  set C := σ.toPEquiv.toMatrix * B * τ.toPEquiv.toMatrix with h_step_29206
  have hC : ∀ i k, C i k = B (σ i) (τ k) := fun i k => by
    simp [h_step_29206, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, τ]
  have aux_sym_9176 : C 0 0 = B i₀ k₀ := by simp [hC, σ, τ]
  have h_step_20122 : ∀ i k, w (C i k) ≤ w (C 0 0) := fun i k => by
    rw [hC, aux_sym_9176]; exact hmax (σ i, τ k)
  have h_step_33049 : ∀ i k, w (C i k) ≤ 1 := fun i k => by rw [hC]; exact hB _ _
  have hp : C 0 0 ≠ 0 := aux_sym_9176 ▸ hz
  have hquot : ∀ i k, w (-(C i k / C 0 0)) ≤ 1 := fun i k => by
    rw [map_neg_eq_map, map_div₀]
    exact div_le_one_of_le₀ (h_step_20122 i k) (apply_nonneg w _)
  refine ⟨matrixDef_180 (fun i => -(C i 0 / C 0 0)) * σ.toPEquiv.toMatrix,
    τ.toPEquiv.toMatrix * auxDef_5909 (fun k => -(C 0 k / C 0 0)), C 0 0,
    Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0,
    of_matrix_lem_178 w (aux_lem_33388 w _ fun i => hquot i 0) (matrix_lem_114 w σ),
    of_matrix_lem_178 w (matrix_lem_114 w τ) (aux_lem_1882 w _ fun k => hquot 0 k), ?_,
    fun i k => ?_⟩
  · rw [← matrix_lem_99 C hp, h_step_29206]
    simp only [Matrix.mul_assoc]
  · rw [of_apply, sub_eq_add_neg]
    refine (FinitePlace.add_le w _ _).trans (max_le (h_step_33049 _ _) ?_)
    rw [map_neg_eq_map]
    exact aux_le_lem_8625 w (h_step_33049 _ _) (h_step_20122 _ _)

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Matrix
open scoped Classical

namespace AuxNs3061

variable {F ι : Type} [Field F] {n : ℕ}

theorem sum_le_of_number_field_place_lem_4 [NumberField F] (w : FinitePlace F) (c b : Fin n → F) (hc : ∀ r, w (c r) ≤ 1)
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

end AuxNs3061

open AuxNs3061 in
theorem aux_lem_8839 : AuxNs3061 := by
  intro hInj h_step_42618 F ι _ _ _ _ n M Φ w hM aux_sym_6395 hint
  have hN : Function.Injective (Φ w * M).mulVec := by
    intro a b hab
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hab
    exact hM ((mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (Ne.isUnit aux_sym_6395))) hab)
  obtain ⟨τ, hτ, hmax, hrows⟩ := h_step_42618 F ι w.1 n (Φ w * M) (hInj F ι n _ hN)
  refine ⟨τ, hτ, hmax, ?_⟩
  ext a
  simp only [placeMatrixFinsetDef_2, Finset.mem_singleton, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun r => h1 w rfl (τ r), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    intro v aux_sym_6589 l
    rw [aux_sym_6589]
    obtain ⟨c, hc, aux_sym_446⟩ := hrows l
    rw [sum_eq_of_matrix_lem _ τ l c aux_sym_446 a]
    exact sum_le_of_number_field_place_lem_4 w c _ hc h1

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Matrix

theorem aux_lem_2393 : auxDef_2858 := by
  intro h_step_17145 h_step_20409 F ι _ _ _ _ n M Φ G w o hG hinj aux_sym_6395 hint hbound
  obtain ⟨τ, hτ, -, h_step_10179⟩ := h_step_17145 F ι n M Φ w hinj aux_sym_6395 hint
  have h_step_12289 := h_step_20409 F n ((Φ w * M).submatrix τ id) w G (hG.trans h_step_10179) hτ
    (fun i k => hint (τ i) k)
  have hpos : 0 < w ((Φ w * M).submatrix τ id).det := FinitePlace.pos_iff.mpr hτ
  calc Real.exp (-o) = (Real.exp o)⁻¹ := Real.exp_neg o
    _ ≤ (w ((Φ w * M).submatrix τ id).det)⁻¹ := inv_anti₀ hpos (hbound τ)
    _ ≤ _ := h_step_12289

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Matrix AuxNs2021

namespace AuxNs2742

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}

omit [Fintype ι] in
theorem le_of_place_matrix_lem_4 (w : FinitePlace F) (A : Matrix ι (Fin n) F) (a : Fin n → F)
    (hA : ∀ l k, w (A l k) ≤ 1) (ha : ∀ k, w (a k) ≤ 1) (l : ι) : w ((A *ᵥ a) l) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine sum_le_lem_184 w _ _ fun k _ => ?_
  rw [map_mul]
  simpa using mul_le_mul (hA l k) (ha k) (apply_nonneg w _) zero_le_one

theorem aux_lem_27075 {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (h : ∀ k, Pi.single k 1 ∈ auxDef_3356 M Φ) (w : FinitePlace F) (l : ι) (k : Fin n) :
    w ((Φ w * M) l k) ≤ 1 := by
  have hk : ∀ (w : FinitePlace F) l, w (((Φ w * M) *ᵥ Pi.single k 1) l) ≤ 1 := h k
  simpa [Matrix.mulVec_single_one] using hk w l

def auxDef_12090 (x : F) (hx : IsIntegral ℤ x) : 𝓞 F := ⟨x, (mem_integralClosure_iff ℤ F).2 hx⟩

omit [NumberField F] in
@[simp] theorem aux_eq_lem_12462 (x : F) (hx : IsIntegral ℤ x) : (auxDef_12090 x hx : F) = x := rfl

theorem aux_ne_zero_lem_16 (G : AddSubgroup (Fin n → F)) (N : ℕ) (hN : 0 < N)
    (hG : ∀ a ∈ G, ∀ k, IsIntegral ℤ ((N : F) * a k)) :
    ((auxDef_8717 F n).addSubgroupOf G).index ≠ 0 := by
  let I : Ideal (𝓞 F) := Ideal.span {(N : 𝓞 F)}
  have hI : I ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hN.ne'
  have : Finite (𝓞 F ⧸ I) := I.finiteQuotientOfFreeOfNeBot hI
  let f : G →+ (Fin n → 𝓞 F ⧸ I) :=
    { toFun := fun a k => Ideal.Quotient.mk I (auxDef_12090 ((N : F) * a.1 k) (hG a.1 a.2 k))
      map_zero' := by
        funext k
        simp only [AddSubgroup.coe_zero, Pi.zero_apply, mul_zero]
        exact (Ideal.Quotient.mk I).map_zero
      map_add' := fun a b => by
        funext k
        refine (congrArg (Ideal.Quotient.mk I) ?_).trans (map_add _ _ _)
        exact RingOfIntegers.ext (by simp [mul_add]) }
  have aux_sym_5181 : f.ker ≤ (auxDef_8717 F n).addSubgroupOf G := by
    intro a ha
    rw [AddSubgroup.mem_addSubgroupOf]
    intro k
    have hk := congr_fun ((AddMonoidHom.mem_ker).1 ha) k
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hk)
    have hc' : ((auxDef_12090 _ (hG a.1 a.2 k) : 𝓞 F) : F) = (((N : 𝓞 F) * c : 𝓞 F) : F) :=
      congrArg _ hc
    rw [aux_eq_lem_12462] at hc'
    push_cast at hc'
    have hN' : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
    rw [mul_left_cancel₀ hN' hc']
    exact RingOfIntegers.isIntegral_coe c
  have hf : f.ker.index ≠ 0 := by
    rw [AddSubgroup.index_ker]
    exact Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩
  exact ne_zero_of_dvd_ne_zero hf (AddSubgroup.index_dvd_of_le aux_sym_5181)

end AuxNs2742

open AuxNs2742 in
theorem aux_lem_8467 : AuxNs2742 := by
  intro F ι _ _ _ _ n M Φ S T G G' hst hunit hG hG'
  refine ⟨fun a ha => ?_, fun a ha => ?_, ?_⟩
  · have ha' : ∀ k, IsIntegral ℤ (a k) := ha
    rw [← SetLike.mem_coe, hG']
    refine ⟨fun w _ l => le_of_place_matrix_lem_4 w _ a (aux_lem_27075 hunit w) ?_ l,
      fun w _ k => aux_le_lem_8623 w (ha' k)⟩
    exact fun k => aux_le_lem_8623 w (ha' k)
  · rw [← SetLike.mem_coe, hG'] at ha
    rw [← SetLike.mem_coe, hG]
    intro w l
    by_cases hw : w ∈ T
    · exact ha.1 w hw l
    · exact le_of_place_matrix_lem_4 w _ a (aux_lem_27075 hunit w) (ha.2 w hw) l
  · obtain ⟨N, hN, hden⟩ := aux_lem_904 F ι n M Φ S hst
    refine aux_ne_zero_lem_16 G N hN fun a ha k => hden a ?_ k
    rw [← hG]
    exact ha

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module Matrix
open scoped Classical

namespace AuxNs4773
open AuxNs2021
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem iff_of_place_matrix_lem (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) (a : Fin n → F) :
    a ∈ placeMatrixComapDef w B ↔ ∀ k, w ((B *ᵥ a) k) ≤ 1 := Iff.rfl

theorem le_of_place_matrix_lem_4 (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F)
    (hB : ∀ i k, w (B i k) ≤ 1) (a : Fin n → F) (ha : ∀ k, w (a k) ≤ 1) (r : Fin n) :
    w ((B *ᵥ a) r) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine sum_le_lem_184 w _ _ fun k _ => ?_
  rw [map_mul]
  calc w (B r k) * w (a k) ≤ 1 * 1 :=
        mul_le_mul (hB r k) (ha k) (AbsoluteValue.nonneg w.1 _) zero_le_one
    _ = 1 := one_mul 1

theorem aux_lem_29989 : auxDef_13511 := by
  intro hA h_step_15425 F _ _ n B w G hG aux_sym_6395 hB
  have h_step_23595 : ∀ a, a ∈ G ↔ (∀ r, w ((B *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1 := by
    intro a; rw [← SetLike.mem_coe, hG]; rfl
  have hI : G ⊓ placeDef_7 n w = auxDef_8717 F n := by
    ext a
    simp only [AddSubgroup.mem_inf, h_step_23595]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩ k
      refine of_place_lem_7 fun v => ?_
      by_cases aux_sym_6589 : v = w
      · subst aux_sym_6589; exact h2 k
      · exact h1 v aux_sym_6589 k
    · intro ha
      have ha' : ∀ v : FinitePlace F, ∀ k, v (a k) ≤ 1 := fun v k => aux_le_lem_8623 v (ha k)
      exact ⟨⟨le_of_place_matrix_lem_4 w B hB a (ha' w), fun v _ k => ha' v k⟩, ha' w⟩
  have hS : G ⊔ placeDef_7 n w = placeMatrixComapDef w B := by
    apply le_antisymm
    · refine sup_le (fun a ha => ?_) (fun a ha => ?_)
      · exact ((h_step_23595 a).mp ha).1
      · exact le_of_place_matrix_lem_4 w B hB a ha
    · intro x hx
      choose a aux_sym_4153 aux_sym_2090 using fun k => hA F w (x k)
      have hxa : x - a ∈ placeDef_7 n w := fun k => aux_sym_4153 k
      have haG : a ∈ G := by
        refine (h_step_23595 a).mpr ⟨fun r => ?_, fun v aux_sym_6589 k => aux_sym_2090 k v aux_sym_6589⟩
        have e : B *ᵥ a = B *ᵥ x - B *ᵥ (x - a) := by
          rw [Matrix.mulVec_sub]; abel
        rw [e, Pi.sub_apply, sub_eq_add_neg]
        exact (FinitePlace.add_le w _ _).trans (max_le ((iff_of_place_matrix_lem w B x).mp hx r)
          (by rw [map_neg_eq_map]; exact le_of_place_matrix_lem_4 w B hB _ hxa r))
      have : x = a + (x - a) := by abel
      rw [this]
      exact AddSubgroup.add_mem_sup haG hxa
  have hcard := h_step_15425 F n w B aux_sym_6395 hB
  rw [← hcard, placeDef_12]
  apply le_of_eq
  change ((placeDef_7 n w).relIndex (placeMatrixComapDef w B) : ℝ) = ((auxDef_8717 F n).relIndex G : ℝ)
  rw [← hS, AddSubgroup.relIndex_sup_right, ← hI, AddSubgroup.inf_relIndex_left]

end AuxNs4773

theorem aux_lem_12090 : AuxNs4773 :=
  aux_lem_7418 aux_lem_25997
    (aux_lem_5008 aux_lem_12372 aux_lem_3656 aux_lem_24620 (aux_lem_14867 aux_lem_26236)
      (aux_lem_18300 aux_lem_904 aux_lem_23608 aux_lem_8467
        (aux_lem_21816 aux_lem_8440 aux_lem_8283 aux_lem_32006 aux_lem_4749
          aux_lem_11195 aux_lem_9436 AuxNs4773.aux_lem_29989 aux_lem_3656
          aux_lem_24620 aux_lem_8839 aux_lem_2393)
        aux_lem_15908 aux_lem_28688) aux_lem_20838)

end aux_sym_5167.AuxNs1036

end
