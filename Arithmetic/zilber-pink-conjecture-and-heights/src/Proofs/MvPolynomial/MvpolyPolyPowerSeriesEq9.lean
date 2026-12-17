import Proofs.Matrix.MatrixDetSubmodule58
import Proofs.MvPolynomial.MvpolyPolyMatrixEq75
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
open IsLocalRing MvPolynomial aux_sym_6671.E.MvpolyPolyNs84
variable {Λ : AuxStruct24 l} {k : Type} [Field k] {g g' θ θ' : aux_sym_5046 n k}

def ev (c : k →+* R) (P : aux_sym_5046 n R) : MvPolynomial (Fin n × Fin n) k →+* R := eval₂Hom c fun i => P i.1 i.2
theorem aux_lem_7174 {A : Type} [CommRing A] (φ : R →+* A) (c : k →+* R) (P : aux_sym_5046 n R) (f) : φ (ev c P f) = ev (φ.comp c) (φ.mapMatrix P) f :=
  map_eval₂Hom _ _ φ f
theorem aux_lem_23598 (g : aux_sym_5046 n k) : (ev (.id k) g).mapMatrix (of fun i j => X (i, j)) = g := by ext; simp [ev]
theorem aux_lem_6943 (g h : aux_sym_5046 n k) : (ev (.id k) g).mapMatrix ((C : k →+* _).mapMatrix h) = h := by ext; simp [ev]
theorem aux_lem_17006 [IsAlgClosed k] {S : Submonoid (aux_sym_5046 n k)} (aux_sym_1850 : S ≤ AuxNs5709 S) (𝔭 : Ideal (MvPolynomial (Fin n × Fin n) k)) [𝔭.IsPrime]
    (hS : ∀ A, A ∈ S ↔ ∀ f ∈ 𝔭, ev (.id k) A f = 0) {q : ℕ} (hq : 2 ≤ q) (e : θ * θ' = 1) (hF : ∀ g ∈ S, θ * g.map (· ^ q) * θ' ∈ S)
    (hg : g ∈ S) : ∃ h ∈ S, h * g = θ * h.map (· ^ q) * θ' := by
  let π := Ideal.Quotient.mkₐ k 𝔭
  let c := algebraMap k (MvPolynomial (Fin n × Fin n) k ⧸ 𝔭)
  let x : aux_sym_5046 n (MvPolynomial (Fin n × Fin n) k ⧸ 𝔭) := of fun i j => π (X (i, j))
  have e1 : ∀ (χ : (MvPolynomial (Fin n × Fin n) k ⧸ 𝔭) →ₐ[k] k) (y : aux_sym_5046 n _) f, ev (.id k) (χ.toRingHom.mapMatrix y) f = χ (ev c y f) := fun χ y f =>
    ((aux_lem_7174 χ.toRingHom c y f).trans (by rw [show χ.toRingHom.comp c = .id k from RingHom.ext χ.commutes])).symm
  have pt : ∀ χ : (MvPolynomial (Fin n × Fin n) k ⧸ 𝔭) →ₐ[k] k, χ.toRingHom.mapMatrix x ∈ S := fun χ => (hS _).2 fun f hf => (e1 χ x f).trans
    ((congrArg χ ((DFunLike.congr_fun (aeval_unique π).symm f).trans (Ideal.Quotient.eq_zero_iff_mem.2 hf))).trans (map_zero χ))
  have hd : IsUnit x.det := by_contra fun e => by
    obtain ⟨Q, aux_sym_4884, aux_sym_6486⟩ := exists_max_ideal_of_mem_nonunits e
    obtain ⟨χ, hχ⟩ := aux_lem_593 (k := k) Q aux_sym_4884
    exact (isUnit_det_of_right_inverse (aux_sym_1850 (pt χ)).choose_spec.2.1).ne_zero ((χ.toRingHom.map_det x).symm.trans ((hχ _).2 aux_sym_6486))
  obtain ⟨y, hy⟩ : ∃ y, x * y = c.mapMatrix θ * x.map (· ^ q) * c.mapMatrix θ' := ⟨_, mul_nonsing_inv_cancel_left x _ hd⟩
  have hχ : ∀ χ : (MvPolynomial (Fin n × Fin n) k ⧸ 𝔭) →ₐ[k] k, χ.toRingHom.mapMatrix x * χ.toRingHom.mapMatrix y = θ * (χ.toRingHom.mapMatrix x).map (· ^ q) * θ' := fun χ => by
    rw [← map_mul, hy, map_mul, map_mul]
    exact congrArg₂ _ (congrArg₂ _ (Matrix.ext fun _ _ => χ.commutes _) (Matrix.ext fun i j => map_pow χ _ _)) (Matrix.ext fun _ _ => χ.commutes _)
  let φ := Ideal.Quotient.liftₐ 𝔭 (aeval fun i => y i.1 i.2) fun f hf => by
    refine Ideal.mem_bot.1 ((IsJacobsonRing.out inferInstance Ideal.isRadical_bot).le (Ideal.mem_sInf.2 fun {Q} hQ => ?_))
    obtain ⟨χ, h1⟩ := aux_lem_593 (k := k) Q hQ.2
    obtain ⟨r, r1, -, r2⟩ := aux_sym_1850 (pt χ)
    have := mul_mem r1 (hF _ (pt χ))
    rw [← hχ, ← mul_assoc, r2, one_mul] at this
    exact (h1 _).1 ((e1 χ y f).symm.trans ((hS _).1 this f hf))
  have hφ : ∀ i j, φ (x i j) = y i j := fun i j => aeval_X _ (i, j)
  have hx : x.map (· ^ q) = c.mapMatrix θ' * (x * (y * c.mapMatrix θ)) := by
    rw [← mul_assoc x, hy, mul_assoc, ← map_mul, ← mul_assoc, ← mul_assoc, ← map_mul, mul_eq_one_comm.1 e, map_one, one_mul, mul_one]
  have hi : φ.toRingHom.IsIntegral := fun z => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective k 𝔭 z
    induction f using MvPolynomial.induction_on with
    | C c => exact ((φ.commutes c).trans (π.commutes c).symm) ▸ φ.toRingHom.isIntegralElem_map
    | add f g hf hg => rw [map_add]; exact hf.add _ hg
    | mul_X f i hf =>
      rw [map_mul]
      refine hf.mul _ (of_ring_hom_sum_lem φ.toRingHom hq (fun j : Fin n × Fin n => x j.1 j.2)
        (fun a j => c (θ' j.1 a.1) * ∑ s, x a.2 s * c (θ s j.2)) (fun j => (congrFun₂ hx j.1 j.2).trans ?_) i)
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, map_mul, map_sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ, c, AlgHom.commutes,
        RingHom.mapMatrix_apply, map_apply, Finset.mul_sum _ _ (algebraMap k _ (θ' _ _)), ← Finset.mul_sum _ _ (x _ _)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum, mul_left_comm]
  let ψ := Ideal.Quotient.liftₐ 𝔭 (aeval fun i => g i.1 i.2) ((hS _).1 hg)
  obtain ⟨Q, aux_sym_4884, aux_sym_6486⟩ := @Ideal.exists_ideal_over_maximal_of_isIntegral _ _ _ _ φ.toRingHom.toAlgebra
    (@Algebra.IsIntegral.mk _ _ _ _ φ.toRingHom.toAlgebra hi) (RingHom.ker ψ)
    (RingHom.ker_isMaximal_of_surjective ψ fun c => ⟨_, ψ.commutes c⟩) ((ring_hom_eq_lem_54 _ hi).le.trans bot_le)
  obtain ⟨χ, h1⟩ := aux_lem_593 (k := k) Q aux_sym_4884
  refine ⟨_, pt χ, (congrArg _ (Matrix.ext fun i j => Eq.symm ?_)).trans (hχ χ)⟩
  have h2 : χ (φ (x i j - algebraMap k _ (g i j))) = 0 := (h1 _).2 (aux_sym_6486.ge (RingHom.mem_ker.2 (by
    rw [map_sub, ψ.commutes, show ψ (x i j) = g i j from aeval_X _ (i, j)]
    exact sub_self _)))
  rwa [map_sub, map_sub, hφ, φ.commutes, χ.commutes, sub_eq_zero] at h2
theorem eq_of_local_ring_lem_9 {O M : Type} [CommRing O] [IsLocalRing O] [IsAlgClosed (ResidueField O)] [AddCommGroup M] [Module O M] [IsNoetherian O M]
    (φ : M →+ M) {q : ℕ} (hq : 2 ≤ q) (z : ∀ a ∈ maximalIdeal O, ∀ v : M, a • v = 0) (s : ∀ (a : O) v, φ (a • v) = a ^ q • φ v) (y : M) :
    ∃ v, v + y = φ v := by
  obtain ⟨r, hr⟩ := monotone_stabilizes_iff_noetherian.2 ‹_› ⟨fun r => Submodule.span O ((fun i => φ^[i] y) '' (Finset.range r : Set ℕ)),
    fun a b e => Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 (Finset.range_mono e)))⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' O).1 ((hr _ r.le_succ).ge (Submodule.subset_span ⟨r, by simp, rfl⟩))
  let b : ℕ → Polynomial O := fun i => i.rec (-1) fun i p => (p + Polynomial.C (c i) * Polynomial.X) ^ q
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root ((b r - Polynomial.X).map (residue O)) fun e => by
    have := congrArg Polynomial.natDegree (sub_eq_iff_eq_add'.1 ((Polynomial.map_sub _).symm.trans (Polynomial.eq_C_of_degree_eq_zero e)))
    rw [Polynomial.map_X, Polynomial.natDegree_X_add_C] at this
    cases r with
    | zero => simp [b] at this
    | succ r =>
      rw [Polynomial.map_pow, Polynomial.natDegree_pow] at this
      have := Nat.eq_one_of_mul_eq_one_right this; omega
  obtain ⟨t, rfl⟩ := residue_surjective t
  have h1 := z _ ((residue_eq_zero_iff _).1 ((Polynomial.eval_map_apply _ _).symm.trans ht)) (φ^[r] y)
  have h2 := (Finset.sum_range_succ (fun i => (b i).eval t • φ^[i] y) r).symm.trans (Finset.sum_range_succ' _ r)
  rw [Polynomial.eval_sub, Polynomial.eval_X, sub_smul, sub_eq_zero] at h1
  refine ⟨∑ i ∈ Finset.range r, ((b i).eval t + t * c i) • φ^[i] y, ?_⟩
  rw [map_sum]
  simp only [s]
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hc, ← h1, h2]
  simp [b, Function.iterate_succ_apply', mul_comm t, -Function.iterate_succ]
theorem Std.aux_sym_6 (σ : Std H) {a} (h : 0 < H.wt a ⬝ᵥ 1) : 0 ≤ H.wt a :=
  (σ.base.2 a).resolve_right fun c => h.not_ge (Finset.sum_nonpos fun k _ => by simpa using c k)
variable (γ : aux_sym_8465 H k) (δ : AuxNs1249 H k) (μ : aux_sym_1905 H k)
include γ δ μ
theorem aux_sym_8465.aux_mem_lem_2243 (hm : aux_sym_10576 H.L θ) (e : θ * θ' = 1) (p : θ ∈ aux_sym_7328 H k Λ) (p' : θ ∈ aux_sym_7328 H k (Λ : Set _)ᶜ) (hg : g ∈ G H Λ ⊤) : θ * g * θ' ∈ G H Λ ⊤ := by
  have e' := mul_eq_one_comm.1 e
  obtain ⟨u, u1, v, v1, w, h⟩ := γ.aux_mem_lem_2332 μ (aux_sym_10.aux_sym_6287 γ.aux_sym_8325) (hm.aux_decl_130 e) e' p p'
  obtain ⟨u', aux_sym_8753, aux_sym_10939, u4⟩ := γ.aux_lem_3476 (aux_lem_27901 u1)
  obtain ⟨v', v2, v3, aux_sym_5719⟩ := γ.aux_lem_3476 (aux_lem_27901 v1)
  have e1 := aux_sym_10.aux_eq_lem_16063 (aux_sym_10.aux_eq_lem_16063 aux_sym_10939 e') v3
  have e2 := mul_eq_one_comm.1 e1
  have aux_sym_4428 : ∀ {a}, a ∈ G H Λ ⊤ → a ∈ aux_sym_7328 H k Λ := fun a _ b => aux_sym_3569 (γ.aux_le_lem_5300 a).2 b (aux_sym_10.aux_mem_lem_19 Λ)
  have := mul_mem (mul_mem (aux_lem_27901 v1) (aux_mem_lem_2386 δ ((γ.aux_le_lem_5300 v2).1.mul (hm.mul (γ.aux_le_lem_5300 aux_sym_8753).1)) e2 (h.aux_decl_130 e1) (aux_eq_lem_7985 (h.aux_decl_130 e1) e2) (fun b f => by
    obtain ⟨a, ha⟩ := aux_sym_10.aux_ne_zero_lem_562 e2 b
    exact not_not.1 (mt (h.aux_decl_130 e1 a b) ha) ▸ by_contra fun z => ha (aux_iff_lem_2092.1 (mul_mem (aux_sym_4428 v2) (mul_mem p (aux_sym_4428 aux_sym_8753))) a b z f))
    (mul_mem (mul_mem (aux_lem_27901 u1) hg) aux_sym_8753))) v2
  simpa only [mul_assoc, ← mul_assoc v v', ← mul_assoc u' u, v3, u4, one_mul, mul_one] using this
theorem aux_sym_8465.aux_sym_10974 (hm : aux_sym_10576 H.L g) (e : g * g' = 1) (hs : g ∈ AuxStruct242 H k Λ) (h1 : lead H 1 g ≠ 0) (h2 : ∀ j, lead H (Pi.single j 1) g ≠ 0) :
    g ∈ G H Λ ⊤ := by
  obtain ⟨u, u1, v, v1, m, m1, rfl, aux_sym_1112⟩ := γ.aux_sym_7269 hm e hs (aux_mem_lem_1933 e hs) h1.isUnit
  obtain ⟨m', aux_sym_9946⟩ := m1.1.exists_right_inv
  have aux_sym_3185 := mul_eq_one_comm.1 aux_sym_9946
  have r := fun a b => aux_sym_10.aux_sym_6287 (Λ := ⊤) γ.aux_sym_8325 a b trivial
  obtain ⟨w, h⟩ := γ.aux_sym_176 μ m1.2 aux_sym_9946 (aux_iff_lem_2092.2 fun a b p q => aux_sym_1112 a b (by simpa [show H.wt b = 0 from q] using r a p))
    (γ.aux_sym_1099 (S' := {0}ᶜ) (aux_sym_10576.aux_decl_130 m1.2 aux_sym_9946) aux_sym_3185 (by simp) (aux_iff_lem_2092.2 fun a b p q => aux_sym_1112 a b (Ne.symm (by simpa [show H.wt a = 0 from not_not.1 p] using r b q))))
  have q : ∀ j b, 0 ≤ H.wt b j → 0 ≤ w (H.wt b) j := fun j b f => by_contra fun t => h2 j (by
    rw [aux_lem_3076 (Or.inr (aux_mem_lem_1906 (γ.aux_le_lem_4187 (fun a _ c => show 0 ≤ H.wt a ⬝ᵥ Pi.single j 1 by simpa using γ.aux_sym_8325.aux_sym_6 c.2 j) v1).2).2),
      aux_lem_3076 (Or.inl (aux_mem_lem_1906 (γ.aux_le_lem_4187 (fun a z c => show 0 ≤ H.wt a ⬝ᵥ -Pi.single j 1 by
        simpa using (γ.aux_sym_8325.base.2 a).resolve_left (fun s => (aux_sym_10.aux_lt_lem_574 s z).not_gt (by simpa using c.2)) j) u1).2).1),
      show lead H _ m = 0 from det_eq_zero_of_column_eq_zero ⟨b, by simpa using f⟩ fun a => h a b fun s => t (by simpa [s] using a.2),
      mul_zero, zero_mul])
  have d := (γ.aux_sym_8325.aux_sym_5505 (aux_eq_lem_7985 h aux_sym_9946) (aux_eq_lem_7985 (h.aux_decl_130 aux_sym_9946) aux_sym_3185) (by
    rintro _ ⟨⟨b, rfl⟩, -, f⟩; exact Finset.sum_nonneg fun j _ => by simpa using q j b (γ.aux_sym_8325.aux_sym_6 f j))).2.2
  have aux_sym_3055 : ∀ j, w (Pi.single j 1) = Pi.single j 1 := fun j => by
    obtain ⟨b, hb⟩ := γ.aux_sym_8325.base.1 j
    obtain ⟨a, ha⟩ := γ.aux_sym_8325.aux_mem_lem_1982 ⟨b, hb⟩
    have z : ∀ i, i ≠ j → w (Pi.single j 1) i = 0 := fun i f =>
      le_antisymm (by simpa [ha] using q i a (by simp [ha, f])) (hb ▸ q i b (by simp [hb, f]))
    have := d (Pi.single j 1)
    rw [dotProduct, Finset.sum_eq_single j (fun i _ f => by simp [z i f]) (by simp)] at this
    exact funext fun i => (em (i = j)).elim (fun f => by simpa [f] using this) fun f => by simp [z i f, f]
  refine mul_mem (mul_mem (aux_lem_27901 u1) (aux_lem_7219 (δ.tor m1.2 aux_sym_9946 (fun a b f => h a b fun s => f (sub_eq_zero.2 (s.trans ?_))) fun _ => trivial))) (aux_lem_27901 v1)
  rw [pi_eq_sum_univ' (H.wt b), map_sum]
  simp only [map_zsmul, aux_sym_3055]
theorem aux_sym_8465.aux_decl_184 (h : ∀ f, (∀ a ∈ G H Λ ⊤, ev (.id k) a f = 0) → ev (.id k) g f = 0) : g ∈ G H Λ ⊤ := by
  have z : ∀ {M}, (∀ a ∈ G H Λ ⊤, (ev (.id k) a).mapMatrix M = (0 : aux_sym_5046 n k)) → (ev (.id k) g).mapMatrix M = 0 := fun a =>
    Matrix.ext fun p q => h _ fun b c => congrFun₂ (a b c) p q
  have hm : aux_sym_10576 H.L g := aux_lem_1673 fun i => sub_eq_zero.1 (by
    rw [← aux_lem_23598 g, ← of_ring_hom_lem_21]; exact z fun a b => by rw [of_ring_hom_lem_21, aux_lem_23598, (γ.aux_le_lem_5300 b).1, sub_self])
  have hs : g ∈ AuxStruct242 H k Λ := fun p q c => by simpa [ev] using h (X (p, q)) fun a b => by simpa [ev] using (γ.aux_le_lem_5300 b).2 p q c
  obtain ⟨g', e⟩ : ∃ g', g' * g = 1 := ((isUnit_iff_isUnit_det _).2 (IsUnit.of_mul_eq_one g.det (sub_eq_zero.1 (by
    have := h ((of fun i j => X (i, j)).det * (of fun i j => X (i, j)).det - 1)
    simp only [map_sub, map_mul, map_one, RingHom.map_det, aux_lem_23598] at this
    refine this fun a b => sub_eq_zero.2 (γ.aux_sym_9261.mul_right_cancel ?_)
    rw [one_mul, mul_right_comm, ← det_transpose a, ← det_mul, det_transpose, ← det_mul, (γ.aux_le_lem_5300 b).1.aux_sym_9261 (γ.aux_lem_3476 b).choose_spec.2.1])))).exists_left_inv
  have e' := mul_eq_one_comm.1 e
  have := mt (h (lead H 1 ((C : k →+* _).mapMatrix g' * of fun i j => X (i, j)) *
    ∏ j, lead H (Pi.single j 1) ((C : k →+* _).mapMatrix g' * of fun i j => X (i, j))))
  simp only [map_mul, map_prod, aux_lem_25841, aux_lem_23598, aux_lem_6943, e, aux_lem_29572, not_forall] at this
  obtain ⟨a, a1, a2⟩ := this (by simp)
  obtain ⟨a', a3, aux_sym_6438, -⟩ := γ.aux_lem_3476 a1
  obtain ⟨r, r1, r2, -⟩ := γ.aux_lem_3476 (γ.aux_sym_10974 δ μ ((hm.aux_decl_130 e').mul (γ.aux_le_lem_5300 a1).1) (aux_sym_10.aux_eq_lem_16063 e aux_sym_6438) (aux_mem_lem_1909 (aux_mem_lem_1933 e' hs) (γ.aux_le_lem_5300 a1).2 (aux_sym_10.aux_mem_lem_19 Λ))
    (left_ne_zero_of_mul a2) fun j => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul a2) j (Finset.mem_univ j))
  exact right_inv_eq_right_inv (mul_assoc g' a r ▸ r2) e ▸ mul_mem a1 r1
omit δ μ in
theorem aux_sym_8465.aux_decl_50 [IsAlgClosed k] : (⨅ a ∈ G H Λ (⊤ : Subring k), RingHom.ker (ev (.id k) a)).IsPrime := by
  refine ⟨fun e => RingHom.ker_ne_top _ (top_le_iff.1 (e.ge.trans (iInf₂_le 1 (one_mem _)))), fun {f f'} h => by_contra fun z => ?_⟩
  simp only [Ideal.mem_iInf, RingHom.mem_ker, not_or, not_forall] at h z
  obtain ⟨⟨a, a1, a2⟩, b, aux_sym_8407, aux_sym_6691⟩ := z
  obtain ⟨a', a3, -, aux_sym_6438⟩ := γ.aux_lem_3476 a1
  obtain ⟨F, _, ι, O, B, j, c, s, -, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := aux_lem_553 k
  obtain ⟨p, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := subring_eq_of_ring_hom_lem c (PowerSeries.constantCoeff.comp B.subtype) ((residue O).comp j) (s := s) (by simp [aux_sym_838]) aux_sym_2364 aux_sym_7726 γ.two (mul_mem aux_sym_8407 a3)
  have i := IsFractionRing.injective B (FractionRing B)
  have n0 : ev ((algebraMap B (FractionRing B)).comp c) ((algebraMap B _).mapMatrix (p * c.mapMatrix a)) (f * f') ≠ 0 := by
    rw [← aux_lem_7174, map_ne_zero_iff _ i, map_mul]
    refine mul_ne_zero (fun z => a2 ?_) fun z => aux_sym_6691 ((((residue O).comp j).comp c).injective ?_)
    · have := congrArg (PowerSeries.constantCoeff.comp B.subtype) z
      rwa [aux_lem_7174, map_mul, aux_sym_1492, one_mul, aux_decl_370, RingHom.comp_assoc, p2, PowerSeries.constantCoeff_comp_C, map_zero] at this
    · have := congrArg ((residue O).comp j) z
      rw [aux_lem_7174, map_mul, aux_sym_4257, aux_decl_370, ← map_mul, mul_assoc, aux_sym_6438, mul_one, map_zero] at this
      rwa [aux_lem_7174, map_zero]
  obtain ⟨w, hw⟩ := n0.isUnit.exists_right_inv
  obtain ⟨A, c', χ, e1, e2, aux_sym_3055, g, g1, g2⟩ := spec ((algebraMap B (FractionRing B)).comp c) γ.two
    (aux_sym_6413 (algebraMap B _) (γ.map c).two (mul_mem aux_sym_1323 (aux_sym_6413 c γ.two a1))) w
  rw [g2, ← e1, ← aux_lem_7174] at hw
  have := congrArg χ (Subtype.ext hw : ev c' g (f * f') * ⟨w, aux_sym_3055⟩ = 1)
  rw [map_mul χ, aux_lem_7174, e2, h _ (aux_sym_6413 χ (γ.map c').two g1), zero_mul, map_one] at this
  exact zero_ne_one this
omit γ δ μ
theorem aux_lem_24509 : auxDef_4223 := fun n l H σ => by
  obtain ⟨c1, c0, h1⟩ := σ.aux_sym_9587
  obtain ⟨c2, h2⟩ := aux_lem_14711 (H := H)
  refine ⟨c1 + c2, by omega, fun Λ O _ _ _ _ _ τ q θ hq ok t1 aut aux_sym_3452 g hg => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add O ok.unit'
  have μ := h2 _ le_add_self _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have γ' := γ.map (residue O)
  obtain ⟨θ', e⟩ := aut.1.exists_right_inv
  have aux_sym_4428 : ∀ {A : Type} [CommRing A] (φ : O →+* A), φ.mapMatrix θ ∈ aux_sym_7328 H A Λ ∧ φ.mapMatrix θ ∈ aux_sym_7328 H A (Λ : Set _)ᶜ := fun φ =>
    ⟨aux_iff_lem_2092.2 fun a b p q => (congrArg φ (by_contra fun z => p ((aux_sym_3452 a b z).2 q))).trans (map_zero φ),
      aux_iff_lem_2092.2 fun a b p q => (congrArg φ (by_contra fun z => q ((aux_sym_3452 a b z).1 (not_not.1 p)))).trans (map_zero φ)⟩
  have fr : ∀ h : aux_sym_5046 n O, ((residue O).mapMatrix h).map (· ^ q) = (residue O).mapMatrix (τ.mapMatrix h) := fun h =>
    Matrix.ext fun a b => (map_pow _ _ _).symm.trans (Ideal.Quotient.eq.2 (t1 _)).symm
  have e1 : (residue O).mapMatrix θ * (residue O).mapMatrix θ' = 1 := by rw [← map_mul, e, map_one]
  have := γ'.aux_decl_50 (Λ := Λ)
  obtain ⟨_, a1, a2⟩ := aux_lem_17006 γ'.aux_lem_3476 (⨅ a ∈ G H Λ ⊤, RingHom.ker (ev (.id _) a)) (fun A => ⟨fun a f b => (iInf₂_le A a : _ ≤ RingHom.ker _) b,
    fun a => γ'.aux_decl_184 (δ.map (residue O)) μ fun f b => a f (by simpa only [Ideal.mem_iInf, RingHom.mem_ker] using b)⟩) hq e1 (fun a b => by
      obtain ⟨h, c, rfl⟩ := aux_lem_1765 (residue O) γ.two residue_surjective b
      exact γ'.aux_mem_lem_2243 (δ.map (residue O)) μ (of_ring_hom_lem_175 (residue O) aut.2) e1 (aux_sym_4428 (residue O)).1 (aux_sym_4428 (residue O)).2
        (by rw [fr]; exact aux_sym_6413 _ γ.two (aux_sym_6413 τ γ.two c))) (aux_sym_6413 (residue O) γ.two hg)
  obtain ⟨h, a3, rfl⟩ := aux_lem_1765 (residue O) γ.two residue_surjective a1
  obtain ⟨r, r1, -, r2⟩ := γ.aux_sym_8473 δ (maximalIdeal O) (g := g * θ) τ (fun a b => by simpa using add_mem (t1 a) (Ideal.pow_mem_of_mem _ b q (by omega)))
    aut.2 e (aux_sym_4428 (.id O)).1 (by rwa [mul_assoc, e, mul_one]) (fun A _ _ J ρ sj s1 s2 _ aux_sym_9858 y aux_sym_2778 _ _ _ _ => by
      have := Module.Finite.of_surjective (Algebra.linearMap O A) sj
      have z : ∀ a ∈ maximalIdeal O, ∀ v : (submoduleDef_129 H Λ J).restrictScalars O, a • v = 0 := fun a b v =>
        Subtype.ext (funext fun i => s2 a b _ (v.2.2 i trivial))
      obtain ⟨f, hf⟩ : ∃ f : (submoduleDef_129 H Λ J).restrictScalars O →+ (submoduleDef_129 H Λ J).restrictScalars O, ∀ v, (f v).1 = (algebraMap O A).mapMatrix θ *ᵥ (ρ ∘ v.1) :=
        ⟨AddMonoidHom.mk' (fun v => ⟨_, mem_of_ring_hom_lem_30 ρ aux_sym_9858 (aux_sym_4428 (algebraMap O A)).1 v.2⟩) fun a b => Subtype.ext (show _ *ᵥ (ρ ∘ (a.1 + b.1)) = _ *ᵥ (ρ ∘ a.1) + _ *ᵥ (ρ ∘ b.1) by
          rw [← mulVec_add]; exact congrArg _ (funext fun i => map_add ρ _ _)), fun _ => rfl⟩
      obtain ⟨v, aux_sym_6589⟩ := eq_of_local_ring_lem_9 f hq z (fun a v => by
          rw [← zero_add (a ^ q • _), ← z _ (t1 a) (f v), ← add_smul, sub_add_cancel]
          refine Subtype.ext ?_
          rw [hf, Submodule.coe_smul, Submodule.coe_smul, hf, ← mulVec_smul]
          exact congrArg _ (funext fun i => by simp [Algebra.smul_def, show ρ (algebraMap O A a) = _ from RingHom.congr_fun s1 a])) ⟨y, aux_sym_2778⟩
      exact ⟨v, v.2, (congrArg Subtype.val aux_sym_6589).trans (hf v)⟩) a3 (aux_iff_lem_1830.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, map_mul, ← mul_assoc, a2, fr, mul_assoc, mul_eq_one_comm.1 e1, mul_one]))
  exact ⟨r, r1, (mul_assoc _ _ _).trans r2⟩

end aux_sym_6671.aux_sym_5566
