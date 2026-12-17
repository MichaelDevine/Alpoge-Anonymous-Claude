import Proofs.Padic.PadicMvpolyPolyLe
import Proofs.Padic.PadicMvpolyPolyEq
import Proofs.Matrix.MatrixRingHomSubgroup5
import Proofs.Galois.GaloisNumberFieldValuation8
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly26

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_6671.aux_sym_10769.K
open Matrix Polynomial aux_sym_6671.L
open Lie (aux_sym_1028 AuxNs120)
open NormedSpace (exp)
open AuxNs2111 (aux_sym_7951 aux_sym_7954 aux_decl_331 ev)
open AuxNs5964 (aux_sym_34 One)
open aux_sym_6671.aux_sym_2902 (aux_lem_30736 aux_lem_4726 aux_sym_6724 aux_sym_6933 aux_sym_9260)
variable {n p : ℕ} [f : Fact p.Prime]

theorem AuxNs4143 : complexDef_259 := fun n p _ j a h => by
  choose A hA using h
  obtain rfl : a = 1 + (2 * p : ℤ_[p]) • of A := Matrix.ext fun i i' => eq_add_of_sub_eq' (hA i i')
  exact aux_sym_2757 (j.comp PadicInt.Coe.ringHom) (j.injective.comp Subtype.val_injective) _
theorem aux_decl_380 : auxDef_12293 := fun n p _ j 𝒮 Q h => by
  letI := j.toAlgebra
  obtain ⟨τ, β, s, F, i, rfl⟩ := aux_decl_456 ℚ_[p] Q
  have e : ∀ a, aux_sym_4538 (∑ b ∈ s, β b • (F b).map (algebraMap ℚ_[p] ℂ)) (auxDef_268 j a) = ∑ b ∈ s, ev (.id _) (F b) (aux_decl_331 a) • β b := fun a =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun b _ => (MvPolynomial.smul_eval _ _ _).trans ((mul_comm _ _).trans
      (congrArg (· * _) ((MvPolynomial.eval_map _ _ _).trans (MvPolynomial.eval₂_comp_left j (.id _) _ _).symm))))
  replace h := fun a m => linearIndependent_iff'.1 i s _ ((e a).symm.trans (h a m))
  refine ⟨fun a k => (e a).trans (Finset.sum_eq_zero fun b m => smul_eq_zero_of_left ?_ _), fun Θ k t => (map_sum _ _ _).trans
    (Finset.sum_eq_zero fun b m => (MvPolynomial.smul_eval _ _ _).trans (mul_eq_zero_of_right _ (aux_lem_12728 _ Θ (fun N =>
      by rw [MvPolynomial.eval₂_map]; exact k _ (fun a l => h a l b m) N) t)))⟩
  choose c c1 c2 using k
  exact tendsto_nhds_unique (aux_sym_8312 (F b) a c c2) (tendsto_const_nhds.congr fun l => (h _ (c1 l) b m).symm)
theorem aux_lem_10257 (aux_sym_6249 : aux_sym_9078.aux_sym_3096.auxDef_10730) : complexDef_494 := fun n Φ 𝔞 c h k => by
  obtain ⟨ψ, e⟩ := aux_sym_6249 _ _ ℂ ((Ideal.Quotient.mk 𝔞).comp (MvPolynomial.aeval (R := ℂ) Φ).toRingHom) (MvPolynomial.eval c)
    ((mvpoly_alg_hom_of_sum_lem Φ fun j => ⟨_, h j⟩).trans _ _ (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective))
    fun F m => k F (Ideal.Quotient.eq_zero_iff_mem.1 m)
  have : MvPolynomial.eval (fun i => ψ (Ideal.Quotient.mk 𝔞 (.X i))) = ψ.comp (Ideal.Quotient.mk 𝔞) := MvPolynomial.ringHom_ext
    (fun a => by simpa using (DFunLike.congr_fun e (.C a)).symm) (by simp)
  exact ⟨_, fun g m => by rw [this, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 m, map_zero],
    fun s => by simpa [this] using DFunLike.congr_fun e (.X s)⟩

abbrev aux_sym_10578 (p : ℕ) [Fact p.Prime] : aux_sym_5046 n ℤ →+* aux_sym_5046 n ℤ_[p] := (Int.castRingHom _).mapMatrix
abbrev aux_sym_5355 (m : ℕ) : aux_sym_5046 n ℤ_[p] →+* aux_sym_5046 n (ZMod (p ^ m)) := (PadicInt.toZModPow m).mapMatrix
abbrev aux_sym_8374 (N : ℕ) : aux_sym_5046 n ℤ →+* aux_sym_5046 n (ZMod N) := (Int.castRingHom _).mapMatrix
theorem aux_iff_lem_2028 {m : ℕ} {a b : aux_sym_5046 n ℤ_[p]} : (∀ i i', (p : ℤ_[p]) ^ m ∣ a i i' - b i i') ↔ aux_sym_5355 m a = aux_sym_5355 m b :=
  (forall₂_congr fun _ _ => by rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff]; rfl).trans
    Matrix.ext_iff
theorem aux_eq_lem_14816 (m : ℕ) (A : aux_sym_5046 n ℤ) : aux_sym_5355 m (aux_sym_10578 p A) = aux_sym_8374 _ A := Matrix.ext fun _ _ => map_intCast (PadicInt.toZModPow m) _
theorem aux_iff_lem_622 {m : ℕ} {a : aux_sym_5046 n ℤ_[p]} {A : aux_sym_5046 n ℤ} : (∀ i i', (p : ℤ_[p]) ^ m ∣ a i i' - A i i') ↔ aux_sym_5355 m a = aux_sym_8374 _ A :=
  (aux_iff_lem_2028 (b := aux_sym_10578 p A)).trans (by rw [aux_eq_lem_14816])
theorem aux_eq_lem_15341 {a b : aux_sym_5046 n ℤ_[p]} (h : ∀ m, aux_sym_5355 m a = aux_sym_5355 m b) : a = b :=
  Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun m => congrFun₂ (h m) i j
theorem aux_sym_9304 (u : ℕ → aux_sym_5046 n ℤ) (h : ∀ m, aux_sym_2711 (p ^ m) (u m) (u (m + 1))) : ∃ a : aux_sym_5046 n ℤ_[p], ∀ m, aux_sym_5355 m a = aux_sym_8374 _ (u m) :=
  (aux_lem_1104 u fun m i i' => by exact_mod_cast aux_lem_4726 (h m) i i').imp fun _ k m => aux_iff_lem_622.1 (k m)
theorem aux_lem_24219 {L : MatrixSumStruct n} {a : aux_sym_5046 n ℤ_[p]} {u : ℕ → aux_sym_5046 n ℤ} (h : ∀ m, aux_sym_5355 m a = aux_sym_8374 _ (u m)) {v} (i : aux_sym_2711 (p ^ 1) (v * u 1) 1)
    (k : ∀ m x, aux_sym_2711 (p ^ m) (u m * ad L ℤ x) (ad L ℤ (u m *ᵥ x) * u m)) : AuxNs120 L a := by
  refine ⟨(isUnit_iff_isUnit_det a).2 (by_contra fun z => ?_), fun x => aux_eq_lem_15341 fun m => ?_⟩
  · have : Fact (1 < p ^ 1) := ⟨(pow_one p).symm ▸ f.1.one_lt⟩
    have e := congrArg det ((map_mul (aux_sym_8374 _) _ _).symm.trans ((aux_sym_2902.aux_lem_1067.1 i).trans (map_one (aux_sym_8374 _))))
    rw [det_mul, ← h, ← RingHom.map_det _ a, show PadicInt.toZModPow 1 a.det = 0 from (PadicInt.ker_toZModPow 1).ge (by
      rwa [pow_one, ← PadicInt.maximalIdeal_eq_span_p]), mul_zero, det_one] at e
    exact zero_ne_one e
  choose z hz using fun i => ZMod.intCast_surjective (PadicInt.toZModPow m (x i))
  have e : ∀ (x : aux_sym_3583 n ℤ_[p]) (z : aux_sym_3583 n ℤ), (∀ i, (z i : ZMod (p ^ m)) = PadicInt.toZModPow m (x i)) →
      aux_sym_5355 m (ad L _ x) = aux_sym_8374 _ (ad L ℤ z) := fun x z h => Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply, h, -zsmul_eq_mul]
  rw [map_mul, map_mul, e x z hz, e _ (u m *ᵥ z) fun i => by
    simp [mulVec, dotProduct, hz, show ∀ j, PadicInt.toZModPow m (a i j) = u m i j from congrFun₂ (h m) i], h, ← map_mul, ← map_mul]
  exact aux_sym_2902.aux_lem_1067.1 (k m z)

theorem aux_sym_3463 (aux_sym_1734 : AuxNs5964.auxDef_13856) (fin : AuxNs5964.auxDef_5734) (aux_sym_8421 : aux_sym_2902.aux_sym_3388) : auxDef_191 := fun D C k y l fl hk => by
  have p0 := pow_pos fl.1.pos
  choose! ρ h using fun σ (f : aux_sym_34 k σ) => show ∃ a : aux_sym_5046 D.n ℤ_[l], ∀ u, C.AuxNs1714 σ y y u → ∀ m, aux_sym_5355 m a = aux_sym_8374 _ (u (l ^ m)) from
    let ⟨u, m⟩ := (aux_sym_8421 D C k y hk).2.1 σ f
    (aux_sym_9304 _ fun i => (C.wf _ _ _ _ m).2.2.2.1 _ _ (p0 (i + 1)) (pow_dvd_pow l i.le_succ)).imp fun _ e v m' i =>
      (e i).trans (aux_sym_2902.aux_lem_1067.1 ((fin D C k y hk _ (p0 i)).1 σ u v m m'))
  have mul : ∀ σ τ, aux_sym_34 k σ → aux_sym_34 k τ → ρ (σ * τ) = ρ σ * ρ τ := fun σ τ a b => aux_eq_lem_15341 fun m => by
    obtain ⟨u, c⟩ := (aux_sym_8421 D C k y hk).2.1 σ a
    obtain ⟨v, d⟩ := (aux_sym_8421 D C k y hk).2.1 τ b
    rw [map_mul, h σ a u c, h τ b v d, h _ ((AuxNs5964.aux_decl_371 k).mul_mem a b) _ (C.mul _ _ _ _ _ _ _ d c), map_mul]
  refine ⟨ρ, fun σ f => ?_, fun k' r m σ _ le aux_sym_6612 f => ?_⟩
  · obtain ⟨u, c⟩ := (aux_sym_8421 D C k y hk).2.1 σ f
    obtain ⟨v, -, e⟩ := C.inv _ _ _ _ c
    refine ⟨fun a => ⟨fun ⟨w, d, e⟩ => aux_eq_lem_15341 fun m => (aux_iff_lem_622.1 (e m)).trans (h σ f w d m).symm, fun e => ⟨u, c, fun m =>
      aux_iff_lem_622.2 (e ▸ h σ f u c m)⟩⟩, aux_lem_24219 (h σ f u c) (e _ (p0 1)) fun m x => ((C.wf _ _ _ _ c).2.2.2.2 _ (p0 m) x).1, fun i => ?_,
      fun u c m => aux_iff_lem_622.2 (h σ f u c m)⟩
    induction i with
    | zero => exact aux_eq_lem_15341 fun m => (h 1 (fun _ _ => rfl) _ ((C.one y hk.1 _ _).2 ⟨1, one_mem _,
        ((congrArg (· *ᵥ y) (aux_eq_lem_9070 (R := ℝ))).trans (one_mulVec y)).symm, fun _ _ => aux_sym_6933⟩) m).trans ((map_one _).trans (map_one _).symm)
    | succ i e => rw [pow_succ, mul _ _ ((AuxNs5964.aux_decl_371 k).pow_mem f i) f, e, pow_succ]
  obtain ⟨-, E, _, e⟩ := fin D C k y hk _ (p0 m)
  obtain ⟨q, v, a, b, c⟩ := aux_sym_1734 k' (k' ⊔ E) σ r inferInstance le_sup_left f aux_sym_6612
  have g : aux_sym_34 (k' ⊔ E) (σ⁻¹ * v.σ) := fun z h => σ.symm_apply_eq.2 (c z h)
  have g' : aux_sym_34 k (σ⁻¹ * v.σ) := fun z h => g z ((le.trans le_sup_left) h)
  obtain ⟨u, d⟩ := (aux_sym_8421 D C k y hk).2.1 _ g'
  refine ⟨q, v, a, b, aux_iff_lem_2028.2 ?_⟩
  rw [← mul_inv_cancel_left σ v.σ, mul _ _ (fun z h => f z (le h)) g', map_mul, h _ g' u d,
    show aux_sym_8374 _ (u _) = 1 from (aux_sym_2902.aux_lem_1067.1 (e _ u (fun z h => g z (le_sup_right (a := k') h)) d)).trans (map_one (aux_sym_8374 _)), mul_one]

theorem aux_sym_1707 : auxDef_9054 := fun aux_sym_8421 aux_sym_1524 fin aux_sym_1573 aux_sym_4826 inr S aux_sym_3262 D aux_sym_10991 r₀ fr r2 y k aux_sym_10448 hk => by
  obtain ⟨c, c', ζ, c0, z, aux_sym_3262⟩ := aux_sym_3262 D aux_sym_10991 r₀ r2
  obtain ⟨N, aux_sym_3759, g⟩ := (aux_sym_1573 D _).1 k y hk
  obtain ⟨-, E, _, hE⟩ := fin D _ k y hk r₀ fr.1.pos
  have := hk.2.1
  have := IntermediateField.adjoin.finiteDimensional z.isIntegral
  have lv : ∀ γ ∈ D.aux_sym_5807 3, aux_sym_7426 ℂ γ ∈ AuxNs2478 D.L := fun γ m => by
    obtain ⟨ι⟩ := aux_sym_6671.E.AuxNs4533.aux_lem_11617 (p := 3)
    obtain ⟨a, b⟩ := ((aux_lem_8125 D 3).1 γ).1 m
    refine inr D _ ⟨.of_mul_eq_one _ (aux_eq_lem_10532 γ).1, aux_eq_lem_13218 a⟩ ((congrArg auxDef_6585 (Matrix.ext fun _ _ => map_intCast
      ((ι.symm.toRingHom.comp (algebraMap ℚ_[3] _)).comp PadicInt.Coe.ringHom) _)).mp
      (aux_sym_4826 _ 3 (ι.symm.toRingHom.comp (algebraMap _ _)) (aux_sym_10578 3 γ.1) fun i i' => (IsUnit.mul_left_dvd (PadicInt.isUnit_iff.2
        (PadicInt.norm_natCast_eq_one_iff.2 (by decide : Nat.Coprime 3 2)))).2 ?_))
    simpa [one_apply] using Int.cast_dvd_cast (α := ℤ_[3]) _ _ (b i i')
  refine ⟨c, N * (c' + 3).factorial, k ⊔ E ⊔ .adjoin ℚ {ζ}, mul_pos aux_sym_3759 (Nat.factorial_pos _), inferInstance, fun q v nd o => ?_⟩
  have ok := o.mono (le_sup_left.trans le_sup_left)
  obtain ⟨γ, m⟩ := (aux_sym_8421 D _ k y hk).2.1 _ ok.aux_sym_35
  have aux_sym_4257 : c' + 3 < q := not_le.1 fun h => nd ((Nat.dvd_factorial v.hp.1.pos h).mul_left N)
  obtain ⟨_, e, x, w, 𝔱, _, δ, h, -⟩ := aux_sym_3262 q v y γ o.1 aux_sym_10448 (hE _ _ (o.mono (le_sup_right.trans le_sup_left)).aux_sym_35 m) (by omega)
    ((o.mono le_sup_right).aux_sym_35 ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)) (g q v (fun h => nd (h.mul_right _)) ok) m
  obtain ⟨e0, -, ho, fx, ⟨_, -, -, d0, -⟩, ⟨-, -, B, -, hB, -⟩, ⟨P, p1, p2⟩, eq⟩ := h.frob
  obtain ⟨-, a1, a2, -⟩ := aux_sym_1524 D x h.tor.1.1 δ ho.1 d0 ((aux_lem_31391 (W := LinearMap.eqLocus (aux_sym_4062 δ).mulVecLin .id)).2
    (fun a b => (eq_of_matrix_lem_481 δ a).trans (congrArg aux_sym_8218 (fx a b))) h.tor.1.2.2)
  refine ⟨e, c * e, δ, e0, mul_pos c0 e0, ⟨((isUnit_iff_isUnit_det δ).2 d0.isUnit).map (Rat.castHom ℂ).mapMatrix,
    aux_lem_29620 (Rat.castHom ℂ) ho.1⟩, a1, fun b r => ⟨a2 b r, P, p1, ?_⟩, fun l fl j a lq ⟨u, m', ha⟩ => ?_⟩
  · have := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ δ (p := aeval (C ((q : ℚ) ^ c) * X) P) 
      ((aeval_algHom_apply ((aeval δ).restrictScalars ℤ) _ P).symm.trans ((congrArg (aeval · P) (by
        simp [Algebra.smul_def])).trans p2))) (mem_rootSet.1 r).2
    exact (congrArg (aeval · P) (by simp)).trans ((aeval_algHom_apply ((aeval b).restrictScalars ℤ) _ P).trans this)
  have cp := (Nat.coprime_primes fl.1 v.hp.1).2 lq
  have L : ∀ i, aux_sym_7836.AuxNs34 q (3 * l ^ i) := fun i => ⟨mul_pos three_pos (pow_pos fl.1.pos i), dvd_mul_right _ _,
    .mul_left ((Nat.coprime_primes Nat.prime_three v.hp.1).2 (by omega)) (cp.pow_left i)⟩
  obtain ⟨W, hW⟩ := aux_sym_9304 (p := l) (fun i => (w (3 * l ^ i)).1) fun i => aux_sym_9260 (dvd_mul_left _ 3)
    ((h.aux_sym_6375 _ (L i)).2 _ (L _) (mul_dvd_mul_left 3 (pow_dvd_pow l i.le_succ)))
  have aux_sym_9400 := aux_lem_24219 (L := D.L) hW (v := (w (3 * l ^ 1))⁻¹.1) (by rw [Units.inv_mul]; exact aux_sym_6933) fun i x =>
    (((aux_lem_8125 D 3).1 _).1 (h.aux_sym_6375 _ (L i)).1).1.1 x ▸ aux_sym_6933
  have aux_sym_4731 : ∀ A : aux_sym_5046 D.n ℤ, aux_sym_9735 j (aux_sym_10578 l A) = A.map Int.cast := fun A => Matrix.ext fun _ _ =>
    map_intCast (j.comp PadicInt.Coe.ringHom) _
  refine ⟨aux_sym_9735 j W, ?_, ?_⟩
  · have i := lv _ (inv_mem (h.aux_sym_6375 _ (L 2)).1)
    rw [← one_mul (aux_sym_9735 j W), ← (aux_eq_lem_10532 (w (3 * l ^ 2))).1, mul_assoc]
    refine mul_mem (lv _ (h.aux_sym_6375 _ (L 2)).1) (inr D _ ⟨(IsUnit.of_mul_eq_one _ (aux_eq_lem_10532 _).1).mul (aux_sym_9400.1.map _),
      (aux_sym_9570 i).1.mul (aux_lem_29620 _ aux_sym_9400.2)⟩ ((congrArg auxDef_6585 ((map_mul (aux_sym_9735 j) _ W).trans (congrArg (· * _) (aux_sym_4731 _)))).mp
        (aux_sym_4826 _ l j _ fun s t => (of_prime_lem l).trans (aux_iff_lem_2028.2 ?_ s t))))
    rw [map_mul, aux_eq_lem_14816, hW, ← map_mul, Units.inv_mul, map_one, map_one]
  generalize aux_sym_7311 : q ^ _ = d at hB
  have k : W * aux_sym_10578 l B = d • (a ^ (c * e) * W) := aux_eq_lem_15341 fun i => by
    obtain ⟨s, A, hA⟩ := eq _ (L i)
    have t : q ^ s • ((w (3 * l ^ i)).1 * B - d • (γ (3 * l ^ i) ^ (c * e) * (w (3 * l ^ i)).1)) = l ^ i • (3 * d) • A :=
      Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective (show (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _ by
        rw [map_nsmul, map_sub, map_mul _ _ B, map_nsmul, map_nsmul, map_nsmul, show (Int.castRingHom ℚ).mapMatrix B = _ from hB,
          mul_smul_comm]
        simp only [← Nat.cast_smul_eq_nsmul ℚ]
        push_cast at hA ⊢
        linear_combination (norm := skip) (d : ℚ) • hA
        simp only [RingHom.mapMatrix_apply, Int.coe_castRingHom, aux_sym_7836.aux_sym_3395]
        module)
    replace t := congrArg (aux_sym_8374 (l ^ i)) t
    rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (l ^ i)), ← Nat.cast_smul_eq_nsmul (ZMod (l ^ i)) (l ^ i),
      ZMod.natCast_self, zero_smul, ((ZMod.isUnit_iff_coprime _ _).2 (cp.symm.pow s i)).smul_eq_zero, map_sub, sub_eq_zero] at t
    rw [map_mul, map_nsmul, map_mul, map_pow, aux_eq_lem_14816, hW, aux_iff_lem_622.1 (ha i), ← map_mul, t, map_nsmul, map_mul, map_pow,
      show aux_sym_8374 (l ^ i) (u _) = aux_sym_8374 _ (γ (3 * l ^ i)) from aux_sym_2902.aux_lem_1067.1 (aux_lem_30736 ((fin D _ k y hk _ (pow_pos fl.1.pos i)).1 _ _ _ m' m)
        (((S.C D).wf _ _ _ _ m).2.2.2.1 _ _ (L i).1 (dvd_mul_left _ 3)))]
  replace k := congrArg (aux_sym_9735 j) k
  rw [map_mul, map_nsmul, map_mul, map_pow, aux_sym_4731, show B.map Int.cast = (d : ℂ) • aux_decl_38 δ ^ e from .trans (Matrix.ext fun s t => by
    simpa [aux_sym_7836.aux_sym_3395] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ hB s t)) (congrArg _ (map_pow (Rat.castHom ℂ).mapMatrix δ e)),
    mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ] at k
  exact smul_right_injective _ (Nat.cast_ne_zero.2 (aux_sym_7311 ▸ pow_ne_zero _ v.hp.1.ne_zero)) k

end aux_sym_6671.aux_sym_10769.K
