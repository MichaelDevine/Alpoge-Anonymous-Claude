import Proofs.Matrix.MatrixIdealLocalRing14
import Proofs.Matrix.MatrixLinearMapLocalRing2
import Proofs.Matrix.MatrixDetSubmoduleEq54

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.AuxNs3591
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424 AuxNs4163
open aux_sym_7836 (AuxNs4060)
open Lie (AuxNs120)
open aux_sym_5566 (G T)
open aux_sym_5566.AuxNs3190 (mem_of_ring_hom_subring_lem)

variable {n l m m' p c : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {g g' k P P' P'' : aux_sym_5046 n A} {φ : A →+* A}
theorem aux_sym_1904 (h : IsUnit g) : IsUnit g.det := (isUnit_iff_isUnit_det g).1 h
theorem aux_lem_27455 (a : AuxNs120 H.L g) (b : AuxNs120 H.L g') : AuxNs120 H.L (g * g') := (aux_lem_31527 (aux_iff_lem_1595.2 a) (aux_iff_lem_1595.2 b)).1
theorem aux_lem_16206 (a : AuxNs120 H.L g) : AuxNs120 H.L g⁻¹ := (aux_lem_28887 (aux_iff_lem_1595.2 a)).1
theorem tor (γ : aux_sym_5566.aux_sym_10.AuxNs1249 H A) (a : AuxNs120 H.L g) (h : ∀ i j, g i j ≠ 0 → H.wt i = H.wt j) : g ∈ T H ⊤ :=
  γ.tor a.2 (mul_nonsing_inv _ (aux_sym_1904 a.1)) (fun i j e => by_contra fun z => e (sub_eq_zero.2 (h i j z))) fun _ => trivial
theorem aux_lem_27819 {d : Fin n → A} (i j) (h : diagonal d i j ≠ 0) : H.wt i = H.wt j := by_contra fun e => h (diagonal_apply_ne _ fun z => e (z ▸ rfl))
theorem aux_lem_14785 {f : A →+* B} (i : Function.Injective f) (h : L.aux_sym_10576 H.L (g.map f)) : L.aux_sym_10576 H.L g := fun x => Matrix.map_injective i (by
  simpa only [Matrix.map_mul, ← aux_eq_lem_10227, aux_eq_lem_1058] using h (f ∘ x))
theorem aux_iff_lem_1224 {I : Ideal A} : aux_sym_5566.idealDef_9 I g g' ↔ g.map (Ideal.Quotient.mk I) = g'.map (Ideal.Quotient.mk I) :=
  (forall₂_congr fun _ _ => Ideal.Quotient.eq.symm).trans Matrix.ext_iff
theorem aux_eq_lem_13814 (f : A →+* B) : (1 : aux_sym_5046 n A).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem of_ring_hom_lem_38 (f : A →+* B) [IsLocalHom f] (s : Function.Surjective f) (h2 : IsUnit (2 : A)) :
    G H Λ (⊤ : Subring B) ≤ (G H Λ (⊤ : Subring A)).map f.mapMatrix :=
  sup_le (aux_sym_5566.aux_sym_10381 fun ν u _ _ => by
    obtain ⟨a, e⟩ := s u
    exact ⟨_, aux_sym_5566.aux_lem_7219 (aux_sym_5566.aux_mem_lem_1549 ν (u := (isUnit_of_map_unit f a (e ▸ u.isUnit)).unit) trivial trivial),
      (aux_sym_5566.aux_sym_10593 f ν _).trans (congrArg _ (Units.ext e))⟩) (aux_sym_5566.aux_sym_2393 fun i a b r _ => by
    obtain ⟨r, rfl⟩ := s r
    exact ⟨_, aux_sym_5566.aux_mem_lem_2281 a b trivial, aux_sym_5566.aux_sym_1708 f h2 i r⟩)
theorem eq_of_subring_lem_5 {S S' : Subring A} (a : g ∈ T H S) (b : g' ∈ T H S') : g * g' = g' * g := by
  obtain ⟨_, rfl⟩ := aux_sym_5566.aux_eq_lem_6182 a
  obtain ⟨_, rfl⟩ := aux_sym_5566.aux_eq_lem_6182 b
  exact commute_diagonal _ _
theorem aux_lem_29681 (d : Fin n → A) : AuxNs6441 H μ (diagonal d) := fun _ _ h => diagonal_apply_ne _ fun e => h.ne (e ▸ rfl)
theorem aux_lem_2262 (h : AuxNs4985 φ P P' g) (k : AuxNs4985 φ P' P'' g') : AuxNs4985 φ P P'' (g' * g) := by
  rw [AuxNs4985, ← mul_assoc, k, mul_assoc, h, Matrix.map_mul, mul_assoc]
theorem aux_lem_28022 (u : g * g' = 1) (h : AuxNs4985 φ P P' g) : AuxNs4985 φ P' P g' := by
  rw [AuxNs4985, ← mul_one (_ * P'), ← u, mul_assoc, ← mul_assoc P', h, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, mul_eq_one_comm.1 u,
    aux_eq_lem_13814, one_mul]
theorem aux_eq_zero_lem_920 (σ : aux_sym_5566.Std H) {i} (h : H.wt i ≠ 0) : ∃ j, H.wt j = 0 := by
  obtain ⟨a, -⟩ := Function.ne_iff.1 h
  obtain ⟨j, e⟩ := Finset.card_pos.1 (σ.rank.symm ▸ a.pos)
  exact ⟨j, (Finset.mem_filter.1 e).2⟩

section
variable {F : Type} [Field F] {O : ValuationSubring F} {s : aux_sym_5046 n F}
theorem aux_lem_7977 (κ : aux_sym_3755 H c) (u : IsUnit (c.factorial : O)) (lb : ∀ η ∈ T H (⊤ : Subring F), (∀ i, H.wt i ≠ 0 → ∃ b ∈ O, b * (η i i - 1) = 1) →
      ∀ g ∈ G H ⊤ (⊤ : Subring F), ∀ k ∈ G H ⊤ O.toSubring, η * g = g * k → ∃ t ∈ T H (⊤ : Subring F), ∀ i j, (t * g) i j ∈ O ∧ (t * g)⁻¹ i j ∈ O)
    (hs : s ∈ G H ⊤ ⊤) {x : aux_sym_5046 n O} (a : AuxNs120 H.L x) {d : Fin n → O} (v : ∀ i, H.wt i ≠ 0 → IsUnit (d i - 1))
    (e : (diagonal d).map O.subtype * s = s * x.map O.subtype) :
    ∃ t ∈ T H (⊤ : Subring F), ∃ k ∈ G H ⊤ (⊤ : Subring O), k.map O.subtype = t * s ∧ diagonal d * k = k * x := by
  obtain ⟨γ, δ⟩ := κ.aux_sym_9587 F (of_ring_hom_lem_134 u O.subtype)
  have as := γ.aux_lem_22736 hs
  have aux_sym_3391 : (diagonal d).map O.subtype ∈ T H ⊤ := tor δ (by
    rw [← mul_nonsing_inv_cancel_right s (Matrix.map _ _) (aux_sym_1904 as.1), e]; exact aux_lem_27455 (aux_lem_27455 as (aux_lem_16091 a _)) (aux_lem_16206 as)) (by
    rw [diagonal_map (map_zero _)]; exact aux_lem_27819)
  have h_step_51608 := κ.loc O u x a F O.subtype (by
    rw [← nonsing_inv_mul_cancel_left s (Matrix.map _ _) (aux_sym_1904 as.1), ← e]; exact mul_mem (aux_lem_26682 γ.toAuxStruct77 hs) (mul_mem (aux_sym_5566.aux_lem_7219 aux_sym_3391) hs))
  obtain ⟨t, ht, h⟩ := lb _ aux_sym_3391 (fun i z => let ⟨b, w⟩ := (v i z).exists_left_inv
    ⟨b, b.2, by simpa using congrArg O.subtype w⟩) s hs _ (mem_of_ring_hom_subring_lem O.subtype (κ.aux_sym_9587 O u).1.two (fun a _ => a.2) h_step_51608) e
  have aux_sym_987 := mul_mem (aux_sym_5566.aux_lem_7219 ht) hs
  have aux_sym_2072 := γ.aux_lem_22736 aux_sym_987
  have i := O.subtype_injective
  refine ⟨t, ht, of fun i j => ⟨_, (h i j).1⟩, κ.loc O u _ ⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse
    (B := of fun i j => ⟨_, (h i j).2⟩) (Matrix.map_injective i ?_)), aux_lem_14785 i aux_sym_2072.2⟩ F O.subtype aux_sym_987, rfl, Matrix.map_injective i ?_⟩
  · exact Matrix.map_mul.trans ((mul_nonsing_inv _ (aux_sym_1904 aux_sym_2072.1)).trans (aux_eq_lem_13814 _).symm)
  · refine Matrix.map_mul.trans (Eq.trans ?_ Matrix.map_mul.symm)
    change _ * (t * s) = t * s * _
    rw [← mul_assoc, eq_of_subring_lem_5 aux_sym_3391 ht, mul_assoc, e, mul_assoc]
end
theorem subring_eq_of_ideal_local_ring_lem [IsLocalRing A] [IsDomain B] (κ : aux_sym_3755 H c) (u : IsUnit (c.factorial : A)) {I : Ideal A} (m : I.IsMaximal) {ι : A →+* B}
    (i : Function.Injective ι) {ρ : B →+* A ⧸ I} (r : ρ.comp ι = Ideal.Quotient.mk I)
    (reg : ∀ t₀ ∈ T H (⊤ : Subring A), (∀ i, H.wt i ≠ 0 → IsUnit (t₀ i i - 1)) → ∀ g ∈ G H ⊤ (⊤ : Subring A), aux_sym_5566.idealDef_9 I g t₀ →
      ∃ k ∈ G H ⊤ (⊤ : Subring A), ∃ t ∈ T H (⊤ : Subring A), aux_sym_5566.idealDef_9 I k 1 ∧ k * g = t * k)
    (a : AuxNs120 H.L g) {d : Fin n → A} (v : ∀ i, H.wt i ≠ 0 → IsUnit (d i - 1)) (v' : ∀ i j, H.wt i ≠ H.wt j → IsUnit (d i - d j))
    {k : aux_sym_5046 n B} (hk : k ∈ G H ⊤ ⊤) (e : (diagonal d).map ι * k = k * g.map ι) :
    diagonal d ∈ T H ⊤ ∧ ∃ ε ∈ G H ⊤ (⊤ : Subring A), ∃ t ∈ T H (⊤ : Subring B), ε.map ι = t * k := by
  obtain ⟨γ, δ⟩ := κ.aux_sym_9587 A u
  obtain ⟨γ', δ'⟩ := κ.aux_sym_9587 B (of_ring_hom_lem_134 u ι)
  have : IsLocalHom (Ideal.Quotient.mk I) := IsLocalRing.eq_maximalIdeal m ▸ inferInstanceAs (IsLocalHom (IsLocalRing.residue A))
  have aux_sym_1197 := γ'.aux_lem_22736 hk
  have h_step_15322 := aux_sym_1904 aux_sym_1197.1
  have aux_sym_3391 : diagonal d ∈ T H ⊤ := tor δ ⟨(isUnit_iff_isUnit_det _).2 (by
    have := congrArg det e
    rw [det_mul, det_mul, mul_comm, h_step_15322.mul_right_inj] at this
    exact i ((ι.map_det _).trans (this.trans (ι.map_det _).symm)) ▸ aux_sym_1904 a.1), aux_lem_14785 i (by
    rw [← mul_nonsing_inv_cancel_right k (Matrix.map _ _) h_step_15322, e]; exact (aux_lem_27455 (aux_lem_27455 aux_sym_1197 (aux_lem_16091 a _)) (aux_lem_16206 aux_sym_1197)).2)⟩ aux_lem_27819
  obtain ⟨y, hy, (w : y.map _ = _)⟩ := of_ring_hom_lem_38 _ Ideal.Quotient.mk_surjective γ.two (mem_of_ring_hom_subring_lem ρ γ'.two (fun _ _ => trivial) hk)
  have ay := γ.aux_lem_22736 hy
  have mm : ∀ z : aux_sym_5046 n A, (z.map ι).map ρ = z.map (Ideal.Quotient.mk I) := fun z => r ▸ rfl
  have e1 : (y * g * y⁻¹).map (Ideal.Quotient.mk I) = (diagonal d).map (Ideal.Quotient.mk I) := by
    rw [Matrix.map_mul, Matrix.map_mul, w, ← mm g, ← Matrix.map_mul, ← e, Matrix.map_mul, mm, ← w, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ (aux_sym_1904 ay.1), aux_eq_lem_13814, mul_one]
  obtain ⟨z, hz, t, ht, aux_sym_7014, e2⟩ := reg _ aux_sym_3391 (fun i h => diagonal_apply_eq d i ▸ v i h) _ (by
    letI := Ideal.Quotient.field I
    refine κ.loc A u _ (aux_lem_27455 (aux_lem_27455 ay a) (aux_lem_16206 ay)) _ (Ideal.Quotient.mk I) ?_
    rw [e1]; exact mem_of_ring_hom_subring_lem _ γ.two (fun _ _ => trivial) (aux_sym_5566.aux_lem_7219 aux_sym_3391)) (aux_iff_lem_1224.2 e1)
  obtain ⟨t, rfl⟩ := aux_sym_5566.aux_eq_lem_6182 ht
  have aux_sym_7858 : (z * y).map ι * k⁻¹ * (diagonal d).map ι = (diagonal t).map ι * ((z * y).map ι * k⁻¹) := by
    rw [← mul_assoc, ← Matrix.map_mul, ← mul_assoc, ← e2, mul_assoc z, nonsing_inv_mul_cancel_right _ _ (aux_sym_1904 ay.1), ← mul_assoc,
      Matrix.map_mul (M := g), mul_assoc, mul_assoc, ← nonsing_inv_mul_cancel_left k (g.map ι) h_step_15322, ← e, mul_assoc,
      mul_nonsing_inv_cancel_right _ _ h_step_15322]
  have aux_sym_755 : ((z * y).map ι * k⁻¹).map ρ = 1 := by
    rw [Matrix.map_mul, mm, Matrix.map_mul, aux_iff_lem_1224.1 aux_sym_7014, aux_eq_lem_13814, one_mul, w, ← Matrix.map_mul, mul_nonsing_inv _ h_step_15322, aux_eq_lem_13814]
  refine ⟨aux_sym_3391, _, mul_mem hz hy, _, tor δ' (aux_lem_27455 (aux_lem_16091 (γ.aux_lem_22736 (mul_mem hz hy)) ι) (aux_lem_16206 aux_sym_1197)) fun a b h => ?_,
    (nonsing_inv_mul_cancel_right _ _ h_step_15322).symm⟩
  generalize (z * y).map ι * k⁻¹ = M at aux_sym_7858 aux_sym_755 h
  have aux_sym_6595 : ∀ a b, M a b ≠ 0 → d b = t a := fun a b h => i (mul_left_cancel₀ h (by
    simpa [diagonal_map (map_zero ι), mul_comm] using congrFun₂ aux_sym_7858 a b))
  by_contra f
  have := v' a b f
  rw [aux_sym_6595 a b h, aux_sym_6595 a a fun z => by simpa [z] using congrFun₂ aux_sym_755 a a, sub_self] at this
  exact not_isUnit_zero this

section
variable {q : Fin m → Fin n} (i : Function.Injective q) (w : ∀ a, -1 ≤ H.wt a ⬝ᵥ μ) (r : ∀ a, a ∈ Set.range q ↔ H.wt a ⬝ᵥ μ = -1)
include i w r
theorem aux_eq_lem_8350 (f : AuxNs6441 H μ g) (v : aux_sym_3583 n A) (j) : ∑ a, g (q j) a * v a = ∑ a, g (q j) (q a) * v (q a) :=
  (Fintype.sum_of_injective q i _ _ (fun a h => by
    rw [f _ _ (((r _).1 ⟨j, rfl⟩).trans_lt ((w a).lt_of_ne' (mt (r a).2 h))), zero_mul]) fun _ => rfl).symm
theorem aux_sym_7797 (f : AuxNs6441 H μ g) : (g * g').submatrix q q = g.submatrix q q * g'.submatrix q q :=
  Matrix.ext fun a b => aux_eq_lem_8350 i w r f (fun c => g' c (q b)) a
theorem det_lem_11 {d : Fin n → A} (f : AuxNs6441 H μ k) (f' : AuxNs6441 H μ g) (u : IsUnit (k * g)) (v : ∀ a, H.wt a ≠ 0 → IsUnit (d a - 1))
    (e : k * g' = diagonal d * (k * g)) : IsUnit (g'.submatrix q q - g.submatrix q q).det := by
  refine isUnit_of_mul_isUnit_right (x := (k.submatrix q q).det) ?_
  rw [← det_mul, mul_sub, ← aux_sym_7797 i w r f, ← aux_sym_7797 i w r f, e, aux_sym_7797 i w r (aux_lem_29681 d), ← sub_one_mul, det_mul,
    submatrix_diagonal _ _ i, ← diagonal_one, diagonal_sub, det_diagonal]
  refine (IsUnit.prod_univ_iff.2 fun a => v _ fun z => ?_).mul (isUnit_det_of_right_inverse (B := (k * g)⁻¹.submatrix q q) ?_)
  · simpa [z] using (r _).1 ⟨a, rfl⟩
  · rw [← aux_sym_7797 i w r (aux_sym_3805 f f'), mul_nonsing_inv _ (aux_sym_1904 u), submatrix_one _ i]
end
theorem aux_sym_1211 (γ : aux_sym_6424.AuxStruct77 H μ A) {a : AuxStruct76 n m R} {b : AuxStruct76 n m' R'} {d x y} (h : derivationRingHomSumDef H a b d x y g) (u : AuxNs120 H.L g) (f : AuxNs6441 H μ g) {i}
    (z : H.wt i ⬝ᵥ μ = -1) : (∑ j, d (y (b.t j)) • fun c => y (b.A j c)) i = (g *ᵥ ∑ j, d (x (a.t j)) • fun c => x (a.A j c)) i := by
  rw [derivationRingHomSumDef, u.2, ← eq_sub_iff_add_eq, ← sub_mul, ← L.aux_sym_6328] at h
  by_contra e
  have : 0 ≤ H.wt i ⬝ᵥ μ := γ.aux_sym_8367 (aux_iff_lem_1697.1 (of_det_lem_7 f (aux_sym_1904 u.1).isRegular
    fun a b t => (congrFun₂ h a b).symm.trans ((congrArg d (f a b t)).trans (map_zero d)))) i (sub_ne_zero.2 e)
  omega

end aux_sym_6671.aux_sym_6390.AuxNs3591
