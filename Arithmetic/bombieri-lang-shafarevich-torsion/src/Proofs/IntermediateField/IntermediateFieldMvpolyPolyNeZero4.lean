import Proofs.IntermediateField.IntermediateFieldMvpolyPoly5
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyNeZero3
import Proofs.Derivation.DerivationMvpolySubmoduleIff
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq8
import Proofs.Derivation.DerivationMvpolyMatrixEq22
set_option autoImplicit false

noncomputable section
open MvPolynomial Set IsLocalRing aux_sym_4033 aux_sym_4033.aux_sym_7037 aux_sym_7646.E aux_sym_7646.SmoothCaseInternal

namespace aux_sym_7646.W
namespace aux_sym_9815
variable {N n d a b σ D : ℕ} {K : Type} [Field K] {O : ValuationSubring K} {I : Ideal (aux_sym_123 N K)}

theorem hom (h : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) : ∀ f ∈ I.comap (map O.subtype), ∀ m, homogeneousComponent m f ∈ I.comap (map O.subtype) :=
  fun f p m => Ideal.mem_comap.2 (by rw [aux_lem_15158]; exact h _ p m)

theorem aux_sym_216 [CharZero K] [IsAlgClosed K] (o : AuxStruct3) (la : AuxNs263) (sr : AuxNs1551) (aux_sym_8744 : AuxNs427)
    (aux_sym_3338 : ∀ c ≤ σ, ∀ (F L : Type) [Field F] [CharZero F] [Field L] [Algebra F L] (G : Fin c → aux_sym_123 c F) (x : Fin c → L) (t : aux_sym_123 c F),
      (∀ j, (G j).totalDegree ≤ σ ∧ aeval x (G j) = 0) → aeval x (aux_sym_14 G id id) ≠ 0 → t.totalDegree ≤ 1 →
        ∃ χ : Polynomial F, χ ≠ 0 ∧ χ.natDegree ≤ D ∧ Polynomial.aeval (aeval x t) χ = 0)
    (le : N + d ≤ σ) (aux_sym_5355 : AuxNs6188 n d a b I) {κ : Fin (N - (n + 1)) → Fin N} (i : κ.Injective)
    (aux_sym_4494 : ∀ (k : Type) [Field k] (φ : ResidueField O →+* k) z, aux_sym_7508 (I.comap (map O.subtype)) (φ.comp (residue O)) z → ∃ l ∉ range κ, z l ≠ 0)
    {x : Fin N → ResidueField O} (x0 : x ≠ 0)
    (ta : aux_sym_7508 (I.comap (map O.subtype)) (residue O) x → ∀ v ∈ aux_decl_207 (I.comap (map O.subtype)) (residue O) x, (∀ l ∉ range κ, v l = 0) → v = 0)
    (va : ∀ f ∈ I.comap (map O.subtype), f.IsHomogeneous D → eval₂ (residue O) x f = 0) : aux_sym_7508 (I.comap (map O.subtype)) (residue O) x ∧
      ∃ G : Fin (N - (n + 1)) → aux_sym_123 N O, (∀ j, G j ∈ I.comap (map O.subtype) ∧ (G j).IsHomogeneous D) ∧ eval₂ (residue O) x (aux_sym_14 G id κ) ≠ 0 := by
  classical
  have := aux_decl_184 O
  obtain ⟨aux_sym_10448, hI, -⟩ := (la N n K I).1 d a b aux_sym_5355
  have nN := ((la N n K I).2 aux_sym_10448).2.2 inferInstance
  have aux_sym_8859 : I = aux_decl_279 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext aux_sym_5355.cut
  obtain ⟨P, pr, hP, ln⟩ := aux_sym_5355.integral K (RingHom.id K)
  obtain rfl : P = I := Ideal.ext fun f => by
    rw [hP, show (map (RingHom.id K) : aux_sym_123 N K →+* aux_sym_123 N K) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id, ← AuxNs76.iff_of_ideal_lem_8, aux_sym_8859, AuxNs76.aux_eq_lem_3367]
  obtain ⟨L, _, _, ξ, aux_sym_10007, hξ⟩ := aux_sym_7162 P
  have on : aux_sym_7508 P (algebraMap K L) ξ := ⟨fun z => X_ne_zero (R := K) (⟨0, by omega⟩ : Fin N) (ln _ ((hξ _).2 (by simp [z])) (isHomogeneous_X _ _)), fun f m => (hξ f).1 m⟩
  have aux_sym_5952 : ∀ f, f ∈ P.comap (map O.subtype) ↔ aeval ξ (map O.subtype f) = 0 := fun f => hξ _
  have h_step_38518 : ∀ f, eval₂ ((algebraMap K L).comp O.subtype) ξ f = aeval ξ (map O.subtype f) := fun f => (eval₂_map _ _ _ _).symm
  have it := aux_sym_8744 N O L ((algebraMap K L).comp O.subtype) _ (range κ)ᶜ ξ (hom hI) (fun f m => (h_step_38518 f).trans ((aux_sym_5952 f).1 m)) aux_sym_4494
  obtain ⟨Z, h_step_6602, aux_sym_5944⟩ := aux_sym_3750 _ (residue O) x it
  rw [show range ((algebraMap K L).comp O.subtype) = algebraMap K L '' O from Set.ext fun y =>
    ⟨fun ⟨u, e⟩ => ⟨u, u.2, e⟩, fun ⟨u, m, e⟩ => ⟨⟨u, m⟩, e⟩⟩] at it
  obtain ⟨w, li, hw⟩ := aux_sym_10448.smooth L _ ξ on.1 on.2
  have lF : Subring.closure (algebraMap K L '' O ∪ ξ '' (range κ)ᶜ) ≤ (IntermediateField.adjoin K (ξ '' (range κ)ᶜ)).toSubring := Subring.closure_le.2
    (union_subset (image_subset_iff.2 fun u _ => IntermediateField.algebraMap_mem _ u) (IntermediateField.subset_adjoin K _))
  obtain ⟨inj, aux_sym_5436⟩ := aux_decl_202 o.derive o.aux_sym_7306 i aux_sym_10007 (by omega) li (fun v m f z => hw.le m f ((hξ f).2 z)) fun l =>
    ((it l).map_of_comp_eq (T := IntermediateField.adjoin K (ξ '' (range κ)ᶜ)) ((Subring.subtype _).codRestrict _ fun u => lF u.2) (RingHom.id L) rfl).isAlgebraic
  obtain ⟨G, mG, aux_sym_3888⟩ := aux_ne_zero_lem_731 (algebraMap K L) ξ {g | g ∈ P ∧ g.IsHomogeneous d} i fun v h => inj v (hw.ge (by
    have s : Ideal.span {g | g ∈ P ∧ g.IsHomogeneous d} ≤ AuxNs76.aux_sym_4982 (algebraMap K L) ξ v := Ideal.span_le.2 fun f m => (AuxNs76.eval_iff_of_ring_hom_lem _ _ _ f).2 ⟨on.2 f m.1, h f m⟩
    rw [aux_sym_8859, AuxNs76.eq_of_ideal_ring_hom_lem_20 _ _ _ ⟨on.1, fun f m => ((AuxNs76.eval_iff_of_ring_hom_lem _ _ _ f).1 (s m)).1⟩]
    exact fun f m => ((AuxNs76.eval_iff_of_ring_hom_lem _ _ _ f).1 (s m)).2))
  obtain ⟨θ, hθ⟩ := aux_sym_153 (IntermediateField.adjoin K (ξ '' (range κ)ᶜ)) i fun l m => IntermediateField.subset_adjoin K _ ⟨l, m, rfl⟩
  have : CharZero (IntermediateField.adjoin K (ξ '' (range κ)ᶜ)) := algebraRat.charZero _
  obtain ⟨l, xl⟩ := Function.ne_iff.1 x0
  have one : ∀ s : Fin N → ResidueField O, (∀ u ∈ (· - x) '' Z, ∑ i, s i * u i = 0 → u = 0) → aux_sym_7508 (P.comap (map O.subtype)) (residue O) x ∧
      ∃ f, (f ∈ P.comap (map O.subtype) ∧ f.IsHomogeneous D) ∧ ∃ u ≠ 0, ∀ j, eval₂ (residue O) x (pderiv (κ j) f) = u * s (κ j) := fun s hs => by
    choose t ht using fun l => residue_surjective (s l)
    obtain ⟨χ, aux_sym_551, h_step_51709, h_step_24048⟩ := aux_sym_3338 _ (by omega) _ L (fun j => θ (G j)) (ξ ∘ κ) (θ (∑ l, C (t l : K) * X l))
      (fun j => ⟨(hθ _).2.1.trans ((mG j).2.totalDegree_le.trans (by omega)), (hθ _).1.trans ((hξ _).1 (mG j).1)⟩)
      (by
        rw [show aux_sym_14 (fun j => θ (G j)) id id = θ (aux_sym_14 G id κ) from (congrArg Matrix.det (Matrix.ext fun p q => (hθ (G p)).2.2 q)).trans (θ.map_det _).symm, (hθ _).1]
        exact aux_sym_3888)
      ((hθ _).2.1.trans (IsHomogeneous.sum _ _ 1 fun l _ => isHomogeneous_C_mul_X _ l).totalDegree_le)
    rw [(hθ _).1, show aeval ξ (∑ l, C (t l : K) * X l : aux_sym_123 N K) = ∑ l, (t l : K) • ξ l by simp [Algebra.smul_def]] at h_step_24048
    obtain ⟨f, aux_sym_2417, m, aux_sym_4757, hf, f1, f2⟩ := sr N _ D K L O ξ κ _ t x χ aux_sym_5952 (hom hI) aux_sym_5436 it aux_sym_551 h_step_51709 h_step_24048 fun k _ φ z p q r => by
      obtain ⟨y, my, rfl⟩ := aux_sym_5944 k φ z (fun f e => p f ((aux_sym_5952 f).2 ((h_step_38518 f).symm.trans e))) q
      rw [sub_eq_zero.1 (hs _ ⟨y, my, rfl⟩ (φ.injective (by simpa [ht] using r)))]
    have mF : X l ^ (D - m) * f ∈ P.comap (map O.subtype) ∧ (X l ^ (D - m) * f).IsHomogeneous D :=
      ⟨Ideal.mul_mem_left _ _ aux_sym_2417, by simpa [Nat.sub_add_cancel aux_sym_4757] using (isHomogeneous_X_pow l (D - m)).mul hf⟩
    have z := va _ mF.1 mF.2
    rw [eval₂_mul, eval₂_pow, eval₂_X] at z
    replace z := (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ xl)
    have h_step_8300 : aux_sym_7508 (P.comap (map O.subtype)) (residue O) x := ⟨x0, fun g p => by_contra fun q => f1 ⟨g, p, q⟩ z⟩
    obtain ⟨H, aux_sym_9827, h_step_44952⟩ := aux_ne_zero_lem_731 (residue O) x (P.comap (map O.subtype)) i (ta h_step_8300)
    obtain ⟨u, u0, hu⟩ := f2 H aux_sym_9827 h_step_8300.2 h_step_44952
    refine ⟨h_step_8300, _, mF, x l ^ (D - m) * u, mul_ne_zero (pow_ne_zero _ xl) u0, fun j => ?_⟩
    rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, z, hu, ht, eval₂_pow, eval₂_X]
    ring
  obtain ⟨s₀, h₀⟩ := aux_lem_117 (h_step_6602.image (· - x))
  obtain ⟨s, hs, aux_sym_4711⟩ := aux_ne_zero_lem_1033 (h_step_6602.image (· - x)) i
  choose f aux_sym_2417 u u0 hu using fun p => (one _ (hs p)).2
  refine ⟨(one _ h₀).1, f, aux_sym_2417, ?_⟩
  rw [show eval₂ (residue O) x (aux_sym_14 f id κ) = (Matrix.of fun p j => u p * (Matrix.of fun p j => s p (κ j)) p j).det from
    ((eval₂Hom (residue O) x).map_det _).trans (congrArg Matrix.det (Matrix.ext hu)), Matrix.det_mul_column]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun p _ => u0 p) aux_sym_4711
end aux_sym_9815
open aux_sym_9815

theorem aux_lem_6488 : AuxStruct3 → computableDef_20 → AuxNs263 → mvpolyPolyAevalDef_4 → AuxNs1551 → auxDef_171 → AuxNs427 → evalDef_30 := by
  rintro o e la ⟨c, cc, aux_sym_3338⟩ sr aux_sym_6979 aux_sym_8744
  refine ⟨fun σ => σ + c σ, ((e id c).2 Computable.id cc).1, fun σ => ⟨Nat.le_add_right _ _, fun N n d a b K _ _ O I le aux_sym_5355 aux_sym_10448 cl x x0 va => ?_⟩⟩
  have := aux_decl_184 O
  have aux_sym_6682 := o.subst
  have aux_sym_5952 := hom (O := O) ((la N n K I).1 d a b aux_sym_5355).2.1
  have nN := ((la N n O _).2 aux_sym_10448).2.2 inferInstance
  obtain ⟨w, li, hw⟩ : ∃ w : Fin (n + 1) → Fin N → ResidueField O, LinearIndependent (ResidueField O) w ∧ (aux_sym_7508 (I.comap (map O.subtype)) (residue O) x →
      (Submodule.span (ResidueField O) (range w) : Set _) = aux_decl_207 (I.comap (map O.subtype)) (residue O) x) := by
    by_cases h : aux_sym_7508 (I.comap (map O.subtype)) (residue O) x
    · exact (aux_sym_10448.smooth _ _ x h.1 h.2).imp fun w p => ⟨p.1, fun _ => p.2⟩
    · exact ⟨_, (Pi.basisFun (ResidueField O) (Fin N)).linearIndependent.comp _ (Fin.castLE_injective nN), fun p => absurd p h⟩
  obtain ⟨g', κ, i, aux_sym_4494, ta⟩ := aux_sym_6979 N n _ _ w (((la N n O _).2 aux_sym_10448).2.1 _ (residue O)) (fun f p m => by
    obtain ⟨f, q, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (map_surjective _ residue_surjective)).1 p
    rw [← aux_lem_15158]
    exact Ideal.mem_map_of_mem _ (aux_sym_5952 f q m)) li
  obtain ⟨g, rfl⟩ := lift g'
  have mv : (move (Matrix.GeneralLinearGroup.map O.subtype g) I).comap (map O.subtype) = move g (I.comap (map O.subtype)) := Ideal.ext fun f => by
    rw [Ideal.mem_comap, aux_sym_705.iff_of_ideal_lem_31 aux_sym_6682, aux_sym_705.iff_of_ideal_lem_31 aux_sym_6682, Ideal.mem_comap, ((aux_sym_6682 N O f).2.2.2.2.2.1 K O.subtype).1, ← map_inv]
    rfl
  have aux_sym_5889 : (g.val.map (residue O)).mulVec ((g⁻¹.val.map (residue O)).mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  have k := aux_sym_216 (D := σ + c σ) (O := O) (x := (g⁻¹.val.map (residue O)).mulVec x) o la sr aux_sym_8744
    (fun r h F L _ _ _ _ G y t p q s => (aux_sym_3338 σ r h F L G y t p q s).imp fun χ u => ⟨u.1, u.2.1.trans (Nat.le_add_left _ _), u.2.2⟩) le
    ((o.fld_939 N n a b K I (Matrix.GeneralLinearGroup.map O.subtype g)).2 d aux_sym_5355) i
  rw [mv] at k
  obtain ⟨h_step_8300, G, mG, aux_sym_3888⟩ := k (fun k _ φ z p => aux_sym_4494 k φ z (by rw [← aux_sym_705.matrix_eq_of_ideal_ring_hom_lem aux_sym_6682]; exact (AuxNs76.aux_lem_5924 _ _ φ z).2 p))
    (fun z => x0 (by rw [← aux_sym_5889, z, Matrix.mulVec_zero])) (fun p v q => ta v (by
      rw [aux_sym_705.aux_iff_lem_163 aux_sym_6682, aux_sym_5889] at p
      rw [aux_sym_705.iff_of_ideal_ring_hom_lem_2 aux_sym_6682, aux_sym_5889, ← hw p] at q
      exact q)) fun f p q => by
      rw [← aux_sym_705.eval_lem_30]
      exact va _ ((aux_sym_705.iff_of_ideal_lem_31 aux_sym_6682 g _ f).1 p) ((aux_sym_6682 N O f).2.2.1 _ _ q)
  rw [aux_sym_705.aux_iff_lem_163 aux_sym_6682, aux_sym_5889] at h_step_8300
  obtain ⟨κ', h⟩ := aux_sym_5345.eval_ne_zero_lem_13 _ x aux_sym_6682 g⁻¹ aux_sym_3888
  exact ⟨h_step_8300, _, κ', fun j => ⟨(aux_sym_705.iff_of_ideal_lem_31 aux_sym_6682 g _ _).1 (mG j).1, (aux_sym_6682 N O _).2.2.1 _ _ (mG j).2⟩, h⟩
end aux_sym_7646.W
