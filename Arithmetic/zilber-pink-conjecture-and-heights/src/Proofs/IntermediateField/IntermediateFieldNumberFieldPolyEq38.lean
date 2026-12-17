import Proofs.Matrix.MatrixDetFinrank13
import Proofs.Valuation.ValuationDerivationKaehlerEq5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9823.aux_sym_10149
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_3000 aux_sym_6671.L
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_6058 aux_sym_3395 aux_decl_38 aux_sym_79 AuxNs104)
open aux_sym_6671.AuxNs64
open aux_sym_2902 (AuxNs6696 aux_sym_41 aux_sym_7848 aux_eq_lem_308 aux_lem_10617 aux_sym_3133 aux_lem_25729 aux_eq_lem_8362 aux_iff_lem_1224 aux_iff_lem_888 aux_eq_lem_11842 aux_eq_lem_885 aux_lem_8156)

section
variable {p n : ℕ} {v : aux_sym_360 p} {π : ℂ} {l m o : Type}
open NumberField in
theorem aux_eq_lem_16562 (K : aux_sym_6424) (f : FiniteDimensional ℚ K) : aux_sym_298 fun p v => ∀ j, ∀ x ∈ K, x ∈ v.V → ∃ k : ℤ, ∃ y ∈ v.V, x = k + p ^ j * y := by
  have : NumberField K := {}
  refine of_prime_lem_42 (aux_lem_25320 fun i => aux_mem_lem_2650 (a := algebraMap K ℂ (RingOfIntegers.basis K i)) (Algebra.IsAlgebraic.isAlgebraic _).algebraMap)
    fun p v hp h => ?_
  let A := (integralClosure ℤ ℂ).toSubring ⊓ K.toSubalgebra.toSubring
  have : Algebra.IsIntegral ℤ A := ⟨fun a => (isIntegral_algebraMap_iff (B := ℂ)).1 a.2.1⟩
  have r : ∀ s ∈ K, IsIntegral A s → s ∈ aux_sym_3135 v := fun s m i => by
    have := congrArg (fun a : 𝓞 K => algebraMap K ℂ (algebraMap _ K a)) ((RingOfIntegers.basis K).sum_repr
      ⟨⟨s, m⟩, (isIntegral_algebraMap_iff (B := ℂ)).1 (isIntegral_trans (A := A) _ i)⟩)
    simp only [map_sum, map_zsmul] at this
    exact (show _ = s from this) ▸ sum_mem fun i _ => zsmul_mem (h i) _
  have k : ∀ x ∈ K, x ∈ v.V → x ∈ aux_sym_3135 v := fun x m m' => by
    obtain ⟨f, aux_sym_1305, z⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (Algebra.IsAlgebraic.isAlgebraic (⟨x, m⟩ : K)).algebraMap
    have z' := Polynomial.aeval_primPart_eq_zero aux_sym_1305 z
    rw [Polynomial.aeval_eq_sum_range] at z'
    obtain ⟨s, c, u, i, j⟩ := AuxNs462.T.aux_decl_367 v.V A (fun a h => AuxNs462.T.mem_of_alg_hom_lem_6 h.1 _ (intCast_mem _)) m' _
      (fun i => (f.primPart.coeff i : ℂ)) (fun i => intCast_mem _ _) (by simpa using z') (by_contra fun n =>
        (Nat.prime_iff_prime_int.1 hp).not_unit (f.isPrimitive_primPart p ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => by_contra fun d =>
          n ⟨i, Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero fun e => d (e ▸ dvd_zero _)), eq_of_prime_lem_144 hp d⟩)))
    have c' : s ∈ K := (Subring.closure_le (t := K.toSubalgebra.toSubring)).2 (Set.insert_subset m fun _ h => h.2) c
    have := mul_mem (mem_of_prime_lem_55 hp (r s c' i) u) (r _ (mul_mem c' m) j)
    rwa [inv_mul_cancel_left₀ fun e => by simp [e] at u] at this
  intro j
  induction j with
  | zero => exact fun x _ m => ⟨0, x, m, by simp⟩
  | succ j ih =>
    intro x m m'
    obtain ⟨a, y, b, e⟩ := k x m m'
    obtain ⟨a', y', b', e'⟩ := ih y (by
      rw [show y = (x - a) / p by rw [e, add_sub_cancel_left, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hp.ne_zero)]]
      exact div_mem (sub_mem m (intCast_mem _ _)) (natCast_mem _ _)) b
    exact ⟨a + p * a', y', b', by rw [e, e']; push_cast; ring⟩
theorem coprime_lt_of_prime_lem (hp : p.Prime) {α : aux_sym_5046 n ℚ} (h : AuxNs133 v.V.toSubring (aux_decl_38 α)) : ∃ d : ℕ, 0 < d ∧ d.Coprime p ∧ ∃ A, aux_sym_3395 A = (d : ℚ) • α := by
  refine ⟨∏ s : _ × _, (α s.1 s.2).den, Finset.prod_pos fun _ _ => Rat.den_pos _, Nat.Coprime.prod_left fun s _ =>
    (hp.coprime_iff_not_dvd.2 fun ⟨c, e⟩ => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes (α s.1 s.2).reduced ?_ ⟨c, e⟩)).symm, aux_sym_10118.1 fun i j => ?_⟩
  · refine Int.natCast_dvd.1 (aux_lem_13051 (v := v) hp (Eq.trans_lt (congrArg _ ?_) (aux_sym_10448 (mul_mem (natCast_mem _ c) (h s.1 s.2)) v.lt)))
    rw [← mul_assoc, ← Nat.cast_mul, ← e]
    change _ = _ * ((α s.1 s.2 : ℚ) : ℂ)
    exact_mod_cast (Rat.den_mul_eq_num (α s.1 s.2)).symm
  · obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun s : _ × _ => (α s.1 s.2).den) (Finset.mem_univ (i, j))
    rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]
    exact_mod_cast Rat.den_intCast ((α i j).num * c)
def AuxNs5577 (v : aux_sym_360 p) (π : ℂ) (X : Matrix l m ℂ) : Prop := AuxNs133 v.V.toSubring (π⁻¹ • X)
variable {X Y : Matrix l m ℂ}
theorem AuxNs5577.add (h : AuxNs5577 v π X) (k : AuxNs5577 v π Y) : AuxNs5577 v π (X + Y) := by rw [AuxNs5577, smul_add]; exact AuxNs133.add h k
theorem AuxNs5577.aux_sym_60 (h : AuxNs5577 v π X) (k : AuxNs5577 v π Y) : AuxNs5577 v π (X - Y) := by rw [AuxNs5577, smul_sub]; exact AuxNs133.aux_sym_60 h k
theorem AuxNs5577.r [Fintype m] {A : Matrix m o ℂ} (h : AuxNs5577 v π X) (k : AuxNs133 v.V.toSubring A) : AuxNs5577 v π (X * A) := by
  rw [AuxNs5577, ← Matrix.smul_mul]; exact AuxNs133.mul h k
theorem AuxNs5577.q [Fintype l] {A : Matrix o l ℂ} (h : AuxNs5577 v π X) (k : AuxNs133 v.V.toSubring A) : AuxNs5577 v π (A * X) := by
  rw [AuxNs5577, ← Matrix.mul_smul]; exact AuxNs133.mul k h
theorem aux_lem_32337 {N : ℕ} {A B : aux_sym_5046 n ℤ} (h : aux_sym_2711 N A B) : AuxNs5577 v N (aux_decl_38 (aux_sym_3395 A) - aux_decl_38 (aux_sym_3395 B)) := fun i j => by
  obtain ⟨c, e⟩ := h i j
  rw [show ((N : ℂ)⁻¹ • (aux_decl_38 (aux_sym_3395 A) - aux_decl_38 (aux_sym_3395 B))) i j = (N : ℂ)⁻¹ * (N * c) from congrArg ((N : ℂ)⁻¹ * ·)
    (show ((A i j : ℚ) : ℂ) - (B i j : ℚ) = _ by simpa using congrArg (Int.cast : ℤ → ℂ) e)]
  by_cases z : (N : ℂ) = 0 <;> simp [z]
theorem eq_of_complex_lem_717 {x y : ℂ} (h : v.V.valuation x = 1) (k : v.V.valuation y < 1) : v.V.valuation (x + y) = 1 :=
  (v.V.valuation.map_add_eq_of_lt_left (h ▸ k)).trans h
theorem ne_zero_of_complex_lem_94 {x : ℂ} (h : v.V.valuation x = 1) : x ≠ 0 := fun e => by simp [e] at h
end

variable {D : AuxStruct54} {𝔱 : aux_sym_5898 D.n} {p : ℕ} {v : aux_sym_360 p} {θ : aux_sym_5046 D.n ℚ} {a : aux_sym_3583 D.n ℚ}
theorem aux_lem_29620 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g : aux_sym_5046 D.n R} (h : L.aux_sym_10576 D.L g) : L.aux_sym_10576 D.L (g.map f) := fun x => by
  have e : ∀ i, g.map f * aux_sym_5248 D.L S (Pi.single i 1) = aux_sym_5248 D.L S (g.map f *ᵥ Pi.single i 1) * g.map f := fun i => by
    have := congrArg f.mapMatrix (h (Pi.single i 1))
    rw [map_mul, map_mul] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (aux_eq_lem_10227 f _).symm)).trans
      (this.trans (congrArg (· * g.map f) ((aux_eq_lem_10227 f _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply, apply_ite f]
    · simp
  rw [aux_eq_lem_15803, aux_eq_lem_15803, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem aux_lem_16080 {θ'} (m : D.y₀ ∈ aux_sym_4713 𝔱) (h : L.aux_sym_10576 D.L θ) (i : θ * θ' = 1) (f : ∀ a ∈ 𝔱, θ *ᵥ a = a) : D.Hom D θ := ⟨h, fun y b =>
  (isPreconnected_connectedComponentIn.image (aux_sym_4062 θ *ᵥ ·) (by fun_prop)).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn D.mem, (aux_lem_31391 (W := LinearMap.eqLocus (aux_sym_4062 θ).mulVecLin .id)).2
      (fun a k => (eq_of_matrix_lem_481 θ a).trans (congrArg aux_sym_8218 (f a k))) m⟩
    (Set.forall_mem_image.2 fun _ c => (aux_lem_29620 (Rat.castHom ℝ) h).aux_sym_8060 ((aux_eq_lem_15563 ..).symm.trans ((congrArg _ i).trans aux_eq_lem_4667))
      (connectedComponentIn_subset _ _ c)) ⟨y, b, rfl⟩⟩
theorem aux_sym_3836 (A : aux_sym_5046 D.n ℚ) (x) : aux_sym_135 (aux_sym_8218 (A *ᵥ x)) = aux_decl_38 A *ᵥ aux_sym_135 (aux_sym_8218 x) := (congrArg aux_sym_135 (eq_of_matrix_lem_481 A x)).symm.trans (aux_eq_lem_2452 A _)
theorem aux_sym_741 (x : aux_sym_3583 D.n ℚ) : aux_decl_38 (ad D.L ℚ x) = ad D.L ℂ (aux_sym_135 (aux_sym_8218 x)) := aux_eq_lem_10227 (Rat.castHom ℂ) x
theorem aux_lem_5686 {A B : aux_sym_5046 D.n ℚ} (h : ∀ a ∈ 𝔱, A *ᵥ a = B *ᵥ a) : ∀ x ∈ aux_sym_13 𝔱, aux_decl_38 A *ᵥ x = aux_decl_38 B *ᵥ x :=
  (Submodule.span_le (p := LinearMap.eqLocus (aux_decl_38 A).mulVecLin (aux_decl_38 B).mulVecLin)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (aux_sym_3836 A a).symm.trans ((congrArg (fun x => aux_sym_135 (aux_sym_8218 x)) (h a m)).trans (aux_sym_3836 B a)))
theorem aux_lem_7636 (ρ : aux_sym_9152 D 𝔱) {B} (i : B * (1 - ad D.L ℚ a) = 1) : L.aux_sym_10576 D.L (B * (1 + ad D.L ℚ a)) := fun x => ext_iff_mulVec.2 fun y => by
  have i' := mul_eq_one_comm.1 i
  obtain ⟨u, rfl⟩ : ∃ u, x = (1 - ad D.L ℚ a) *ᵥ u := ⟨B *ᵥ x, by rw [mulVec_mulVec, i', one_mulVec]⟩
  obtain ⟨w, rfl⟩ : ∃ u, y = (1 - ad D.L ℚ a) *ᵥ u := ⟨B *ᵥ y, by rw [mulVec_mulVec, i', one_mulVec]⟩
  have c : B * (1 + ad D.L ℚ a) * (1 - ad D.L ℚ a) = 1 + ad D.L ℚ a := by
    linear_combination (norm := noncomm_ring) i * (1 + ad D.L ℚ a)
  have z : ad D.L ℚ a *ᵥ ad D.L ℚ (ad D.L ℚ a *ᵥ u) *ᵥ ad D.L ℚ a *ᵥ w = 0 := funext fun k => by
    have := aux_sym_5908.aux_sym_5416 ρ.wt (aux_sym_135 (aux_sym_8218 a)) (aux_sym_135 (aux_sym_8218 u)) (aux_sym_135 (aux_sym_8218 w))
    rw [← aux_sym_741, ← aux_sym_3836, ← aux_sym_741, ← aux_sym_3836, ← aux_sym_3836, ← aux_sym_3836] at this
    simpa [aux_sym_135, aux_sym_8218] using congrFun this k
  rw [← mulVec_mulVec _ (ad D.L ℚ _), mulVec_mulVec u, mulVec_mulVec w (B * _), c, ← one_mulVec (ad D.L ℚ _ *ᵥ _), ← congrArg (· *ᵥ _) i,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  refine congrArg _ ?_
  simp only [add_mulVec, sub_mulVec, one_mulVec, aux_sym_5935, aux_sym_6328, mulVec_add, mulVec_sub, z]
  simp only [aux_eq_lem_5927, sub_mulVec, ← mulVec_mulVec, mulVec_sub]
  abel

theorem aux_sym_10685 (aux_sym_8154 : auxDef_1136) : coprimeDef_5 := fun D 𝔱 o => by
  classical
  obtain ⟨ρ⟩ := aux_sym_8154 D 𝔱 o
  obtain ⟨E, E', t, i, h_step_43461, h_step_4581, aux_sym_801, dg⟩ := complex_eq_lem_572 ρ
  obtain ⟨P, p1, p2⟩ := aux_sym_2902.proj 𝔱
  obtain ⟨d₀, P', -, d0, aux_sym_2418, -⟩ := aux_sym_2902.aux_lt_lem_165 P P
  let s := Set.range (fun x : _ × _ => E x.1 x.2) ∪ Set.range (fun x : _ × _ => E' x.1 x.2) ∪ Set.range fun x : _ × _ => ρ.e x.1 x.2
  have aux_sym_8633 := (AuxNs133.mul (M := Eᵀ) (fun x y => h_step_43461 y x) aux_lem_10885).mul h_step_43461
  refine of_prime_lem_42 (aux_lem_18178 (aux_eq_lem_16562 (.adjoin ℚ s) (IntermediateField.finiteDimensional_adjoin ?_)) (aux_lem_27277 (aux_lem_22987 (aux_lem_22987 (aux_lt_lem_1050 (d₀ + 2))
    (aux_lem_22987 (of_matrix_complex_lem_122 h_step_43461) (of_matrix_complex_lem_122 h_step_4581))) (aux_lem_22987 (aux_lem_13018 fun x => aux_lem_13018 fun y => aux_mem_lem_996 (mem_algebraicClosure_iff.2 (ρ.alg x y)))
      (aux_lem_22987 (of_matrix_complex_lem_122 (of_matrix_lem_245 P)) (aux_lem_13018 fun x => aux_lem_13018 fun y => aux_mem_lem_996 (aux_sym_4014.inv_mem (aux_sym_8633 x y))))))))
        fun p v hp ⟨ap, ⟨aux_sym_7269, a, a'⟩, aux_sym_4032, aux_sym_9334, aux_sym_10083⟩ u u' j w aux_sym_3262 => ?_
  · rintro _ ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩)
    exacts [mem_algebraicClosure_iff'.1 (h_step_43461 _ _), mem_algebraicClosure_iff'.1 (h_step_4581 _ _), (ρ.alg _ _).isIntegral]
  have un : ∀ k : ℕ, 0 < k → k < p → v.V.valuation k = 1 := fun k h h' =>
    (Int.cast_natCast (R := ℂ) k) ▸ eq_of_prime_lem_144 hp (mt Int.natCast_dvd_natCast.1 (Nat.not_dvd_of_pos_of_lt h h'))
  have aux_sym_8753 : v.V.valuation 2 = 1 := un 2 two_pos (by omega)
  have aux_sym_3759 := pow_pos hp.pos (j + 1)
  have h_step_47251 : ((p ^ (j + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_3759.ne'
  have πs : ∀ {x}, ((p ^ (j + 1) : ℕ) : ℂ)⁻¹ * x ∈ v.V → v.V.valuation x < 1 := fun {x} h => by
    have := aux_sym_10448 (mul_mem (pow_mem (natCast_mem _ p) j) h) v.lt
    rwa [← mul_assoc, ← pow_succ', ← Nat.cast_pow, mul_inv_cancel_left₀ h_step_47251] at this
  replace ap := ap (j + 1)
  rw [← Nat.cast_pow] at ap
  have fin := w.c _ _ aux_sym_3759 (pow_dvd_pow p j.le_succ)
  have pj : ∀ {X : aux_sym_5046 D.n ℂ}, AuxNs5577 v (p ^ (j + 1) : ℕ) X → AuxNs5577 v (p ^ j : ℕ) X := fun h => by
    have := h.smul (natCast_mem _ p)
    rwa [smul_smul, pow_succ, Nat.cast_mul, _root_.mul_inv_rev, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hp.ne_zero)] at this
  generalize p ^ (j + 1) = N at *
  have i' := mul_eq_one_comm.1 i
  have aux_sym_8600 := fun σ => dg _ _ (ρ.wt σ)
  have aux_sym_4184 : ∀ x ∈ aux_sym_13 𝔱, aux_decl_38 P *ᵥ x = x := fun x m => (aux_lem_5686 (B := 1) (by simpa using p2) x m).trans (by rw [aux_eq_lem_8533, one_mulVec])
  have aux_sym_4423 : ∀ s' : Fin ρ.r → ℂ, (∀ σ, s' σ ∈ IntermediateField.adjoin ℚ s ∧ v.V.valuation (s' σ) = 1 ∧ v.V.valuation (s' σ + 1) = 1) →
      ∃ (d : ℕ) (θ : aux_sym_5046 D.n ℚ) (l : Fin ρ.r → ℂ), d.Coprime p ∧ aux_sym_10430 D D d θ ∧ (∀ a ∈ 𝔱, θ *ᵥ a = a) ∧
        (∀ k, aux_decl_38 θ *ᵥ ρ.e k = l k.1 ^ (1 - (k.2.1 : ℤ)) • ρ.e k) ∧ ∀ σ, (N : ℂ)⁻¹ * (l σ - s' σ) ∈ v.V := fun s' h => by
    let x := ∑ σ, ((s' σ - 1) / (s' σ + 1)) • ρ.e (σ, 1)
    choose b y m e using fun k => ap (∑ σ, _ * ρ.e (σ, 1) k) (sum_mem fun σ _ => mul_mem (div_mem (sub_mem (h σ).1 (one_mem _))
      (add_mem (h σ).1 (one_mem _))) (IntermediateField.subset_adjoin _ _ (.inr ⟨(_, k), rfl⟩))) (sum_mem fun σ _ =>
        mul_mem (mul_mem (sub_mem (aux_mem_lem_1664 (h σ).2.1.le) (one_mem _)) (aux_mem_lem_1664 (by simp [(h σ).2.2]))) (aux_sym_4032 _ _))
    have aux_sym_1303 := (o.1.2.1 _).1 (p1 (aux_sym_7755 b))
    obtain ⟨α, z⟩ : ∃ α : Fin ρ.r → ℂ, ∀ k, aux_decl_38 (ad D.L ℚ (P *ᵥ aux_sym_7755 b)) *ᵥ ρ.e k = (α k.1 * (1 - (k.2.1 : ℂ))) • ρ.e k :=
      ⟨fun σ => ρ.e.repr (aux_sym_135 (aux_sym_8218 (P *ᵥ aux_sym_7755 b))) (σ, 1), fun k => aux_sym_741 _ ▸ (aux_sym_5908.tor ρ.wt fun σ => by
        rw [aux_eq_lem_10312, ← aux_sym_741, aux_lem_5686 (B := 0) (by simpa using aux_sym_1303) _ (ρ.tor σ)]; simp).2 k.1 k.2⟩
    have c : ∀ σ, (N : ℂ)⁻¹ * ((s' σ - 1) / (s' σ + 1) - α σ) ∈ v.V := fun σ => by
      have q : aux_decl_38 P *ᵥ y = (N : ℂ)⁻¹ • (x - aux_sym_135 (aux_sym_8218 (P *ᵥ aux_sym_7755 b))) := by
        rw [aux_sym_3836, ← congrArg (· - _) (aux_sym_4184 x (sum_mem fun σ _ => Submodule.smul_mem _ _ (ρ.tor σ))), ← mulVec_sub, ← mulVec_smul]
        exact congrArg _ (funext fun k => by simp [x, e, aux_sym_135, aux_sym_8218, aux_sym_7755, h_step_47251])
      have := AuxNs133.ad (L := D.L) (aux_sym_9334.aux_sym_317 m)
      rw [q, dg (ad D.L ℂ ((N : ℂ)⁻¹ • (x - aux_sym_135 (aux_sym_8218 (P *ᵥ aux_sym_7755 b))))) (fun k => (N : ℂ)⁻¹ * (((s' k.1 - 1) / (s' k.1 + 1) - α k.1) * (1 - (k.2.1 : ℂ)))) (fun k => by
        simp [aux_sym_8511, aux_sym_6328, ← aux_sym_741, x, sum_eq_of_finset_lem_161, smul_mulVec, sub_mulVec, sum_mulVec, z, ρ.wt, smul_smul, ← sub_smul, sub_mul]), of_subring_lem_23 i a a'] at this
      simpa using this (t.symm (σ, 0))
    have n : ∀ σ, v.V.valuation (1 - α σ) = 1 ∧ v.V.valuation (1 + α σ) = 1 := fun σ => by
      obtain ⟨-, h1, h2⟩ := h σ
      have := ne_zero_of_complex_lem_94 h2
      exact ⟨Eq.trans (congrArg _ (by field_simp; ring)) (eq_of_complex_lem_717 (x := 2 / (s' σ + 1)) (by simp [h2, aux_sym_8753]) (πs (c σ))),
        Eq.trans (congrArg _ (by field_simp; ring)) (eq_of_complex_lem_717 (x := 2 * s' σ / (s' σ + 1)) (by simp [h1, h2, aux_sym_8753])
          ((v.V.valuation.map_neg _).trans_lt (πs (c σ))))⟩
    have dt : ∀ (X : aux_sym_5046 D.n ℚ) (l : _ → ℂ), (∀ k, v.V.valuation (l k) = 1) → (∀ k, aux_decl_38 X *ᵥ ρ.e k = l k • ρ.e k) → X⁻¹ * X = 1 ∧
        AuxNs133 v.V.toSubring (aux_decl_38 X) ∧ ∀ k, aux_decl_38 X⁻¹ *ᵥ ρ.e k = (l k)⁻¹ • ρ.e k := fun X l h q => by
      have r : X⁻¹ * X = 1 := nonsing_inv_mul X (Ne.isUnit fun z => by
        have := (Rat.castHom ℂ).map_det X
        rw [z, map_zero, show (Rat.castHom ℂ).mapMatrix X = _ from dg _ _ q, det_mul_right_comm, i', one_mul, det_diagonal] at this
        exact Finset.prod_ne_zero_iff.2 (fun k _ => ne_zero_of_complex_lem_94 (h _)) this.symm)
      refine ⟨r, dg _ _ q ▸ (of_subring_lem_23 i a a').2 fun k => aux_mem_lem_1664 (h _).le, fun k => ?_⟩
      rw [eq_inv_smul_iff₀ (ne_zero_of_complex_lem_94 (h k)), ← mulVec_smul, ← q, mulVec_mulVec, ← aux_eq_lem_12289, r, aux_eq_lem_8533, one_mulVec]
    obtain ⟨r, -, r'⟩ := dt (1 - ad D.L ℚ (P *ᵥ aux_sym_7755 b)) (fun k => 1 - α k.1 * (1 - (k.2.1 : ℂ))) (by
      rintro ⟨σ, k⟩
      fin_cases k <;> norm_num [n]) fun k => by
        rw [show aux_decl_38 (1 - _) = aux_decl_38 1 - aux_decl_38 _ from map_sub (Rat.castHom ℂ).mapMatrix _ _, aux_eq_lem_8533, sub_mulVec, z, sub_smul, one_mulVec, one_smul]
    have g := aux_lem_7636 ρ r
    have f : ∀ a ∈ 𝔱, ((1 - ad D.L ℚ (P *ᵥ aux_sym_7755 b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ aux_sym_7755 b))) *ᵥ a = a := fun a m => by
      simpa only [← mulVec_mulVec, add_mulVec, sub_mulVec, aux_sym_1303 a m, add_zero, sub_zero, one_mulVec] using congrArg (· *ᵥ a) r
    have q : ∀ k, aux_decl_38 ((1 - ad D.L ℚ (P *ᵥ aux_sym_7755 b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ aux_sym_7755 b))) *ᵥ ρ.e k =
        ((1 + α k.1) / (1 - α k.1)) ^ (1 - (k.2.1 : ℤ)) • ρ.e k := fun k => by
      rw [aux_eq_lem_12289, show aux_decl_38 (1 + _) = aux_decl_38 1 + aux_decl_38 _ from map_add (Rat.castHom ℂ).mapMatrix _ _, aux_eq_lem_8533, ← mulVec_mulVec, add_mulVec, z,
        one_mulVec, mulVec_add, mulVec_smul, r', smul_smul, ← add_smul]
      refine congrArg (· • _) ?_
      obtain ⟨σ, k⟩ := k
      fin_cases k <;> norm_num <;> ring
    generalize (1 - ad D.L ℚ (P *ᵥ aux_sym_7755 b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ aux_sym_7755 b)) = θ at g f q
    obtain ⟨r, m1, r'⟩ := dt θ _ (fun k => by simp [n]) q
    obtain ⟨d, e0, e1, A, e2⟩ := coprime_lt_of_prime_lem hp m1
    obtain ⟨d', aux_sym_6713, g1, A', g2⟩ := coprime_lt_of_prime_lem hp (dt _ _ (fun k => by simp [n]) r').2.1
    have r1 := mul_eq_one_comm.1 r
    refine ⟨d * d', θ, fun σ => (1 + α σ) / (1 - α σ), e1.mul_left g1, aux_iff_lem_2089.2 ⟨mul_pos e0 aux_sym_6713, r1, aux_lem_16080 o.1.1.2.2 g r1 f, aux_lem_16080 o.1.1.2.2 (g.aux_decl_130 r1) r fun a m => by
      conv_lhs => rw [← f a m, mulVec_mulVec, r, one_mulVec], ⟨(d' : ℤ) • A, by rw [aux_sym_7850, e2, smul_smul, mul_comm d]; push_cast; rfl⟩,
        (d : ℤ) • A', by rw [aux_sym_7850, g2, smul_smul]; push_cast; rfl⟩, f, q, fun σ => ?_⟩
    have := ne_zero_of_complex_lem_94 (h σ).2.2
    have := ne_zero_of_complex_lem_94 (n σ).1
    rw [show _ * (_ - s' σ) = -((N : ℂ)⁻¹ * ((s' σ - 1) / (s' σ + 1) - α σ) * ((s' σ + 1) / (1 - α σ))) by field_simp; ring]
    exact neg_mem (mul_mem (c σ) (aux_mem_lem_1664 (by simp [n, (h σ).2.2])))
  have fx : ∀ k, aux_sym_41 u *ᵥ aux_sym_2902.aux_sym_4055 (aux_sym_7755 (P' *ᵥ Pi.single k 1)) = aux_sym_2902.aux_sym_4055 (aux_sym_7755 (P' *ᵥ Pi.single k 1)) := fun k => (aux_sym_2902.aux_iff_lem_1864 w.c).1 (aux_sym_3262 _ (by
    rw [aux_sym_2902.aux_eq_lem_11509, aux_sym_2418, smul_mulVec]; exact 𝔱.smul_mem _ (p1 _)))
  have aux_sym_2935 : aux_decl_38 P = (d₀ : ℂ)⁻¹ • aux_decl_38 (aux_sym_3395 P') := by
    rw [show aux_sym_3395 P' = _ from aux_sym_2418, eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 d0.ne')]; ext; simp
  have aux_sym_10892 : (d₀ : ℂ)⁻¹ ∈ v.V := aux_mem_lem_1664 (by simp [un d₀ d0 (by omega)])
  have mU := aux_lem_15355 (S := v.V.toSubring) (u N)
  have c1 : AuxNs5577 v N ((aux_decl_38 (aux_sym_3395 (u N)) - 1) * aux_decl_38 P) := by
    have := (aux_lem_32337 (v := v) (A := u N * P') (B := P') fun x y => by
      simpa [mul_apply, mulVec, dotProduct, Pi.single_apply] using (aux_sym_2902.aux_iff_lem_1245 w.c).2 (fx y) N aux_sym_3759 x).smul aux_sym_10892
    rwa [smul_comm, aux_eq_lem_7136, aux_eq_lem_12289, ← sub_one_mul, ← mul_smul_comm, ← aux_sym_2935] at this
  have c2 : ∀ σ, AuxNs5577 v N (aux_decl_38 (aux_sym_3395 (u N)) * ad D.L ℂ (ρ.e (σ, 1)) - ad D.L ℂ (ρ.e (σ, 1)) * aux_decl_38 (aux_sym_3395 (u N))) := fun σ => by
    rw [← aux_sym_4184 _ (ρ.tor σ), aux_sym_2935, pi_eq_sum_univ' (ρ.e _)]
    simp only [AuxNs5577, mulVec_sum, mulVec_smul, smul_mulVec, sum_eq_of_finset_lem_161, aux_sym_8511, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_sub_distrib, ← smul_sub, Finset.smul_sum, smul_comm (N : ℂ)⁻¹]
    intro x y
    rw [Matrix.sum_apply]
    refine sum_mem fun k _ => (AuxNs133.smul (AuxNs133.smul ?_ aux_sym_10892) (aux_sym_4032 _ _)) x y
    have e : aux_sym_3395 (ad D.L ℤ (P' *ᵥ Pi.single k 1)) = ((1 : ℕ) : ℚ) • ad D.L ℚ (aux_sym_7755 (P' *ᵥ Pi.single k 1)) :=
      (aux_eq_lem_10227 (Int.castRingHom ℚ) _).trans (one_smul ℚ _).symm
    have := aux_lem_32337 (v := v) (aux_lem_4080 w.c w.c (by rw [← aux_sym_2902.aux_eq_lem_7134, w.h, fx]) e e aux_sym_3759)
    rwa [aux_eq_lem_7136, aux_eq_lem_7136, aux_eq_lem_12289, aux_eq_lem_12289, e, Nat.cast_one, one_smul, aux_sym_741, show aux_sym_135 (aux_sym_8218 (aux_sym_7755 (P' *ᵥ Pi.single k 1))) = aux_decl_38 (aux_sym_3395 P') *ᵥ Pi.single k 1 from
      funext fun x => by simp [aux_sym_135, aux_sym_8218, aux_sym_7755]] at this
  have aux_sym_10146 : AuxNs5577 v N ((aux_decl_38 (aux_sym_3395 (u N)))ᵀ * aux_sym_9261 D.L ℂ * aux_decl_38 (aux_sym_3395 (u N)) - aux_sym_9261 D.L ℂ) := by
    have := aux_lem_32337 (v := v) ((aux_iff_lem_1224 ((AuxNs6696.mul (u := fun N => (u N)ᵀ) (fun _ _ a b x y => w.c _ _ a b y x) (.const (aux_sym_9261 D.L ℤ))).mul w.c)
      (.const (aux_sym_9261 D.L ℤ))).2 (by rw [aux_eq_lem_308, aux_eq_lem_308, aux_lem_10617, show aux_sym_7848 (aux_sym_2902.aux_sym_3395 (aux_sym_9261 D.L ℤ)) = _ from (aux_sym_2902.aux_eq_lem_9349 D.L).symm]; exact w.h.aux_sym_9261 w.i) N aux_sym_3759)
    rwa [aux_eq_lem_7136, aux_eq_lem_7136, aux_eq_lem_12289, aux_eq_lem_12289, aux_sym_6386 (aux_sym_9261 D.L ℤ)] at this
  have h_step_24557 : AuxNs133 (IntermediateField.adjoin ℚ s).toSubalgebra.toSubring (E' * aux_decl_38 (aux_sym_3395 (u N)) * E) := (AuxNs133.mul (fun x y =>
    IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨(x, y), rfl⟩))) (aux_lem_15355 _)).mul fun x y => IntermediateField.subset_adjoin _ _ (.inl (.inl ⟨(x, y), rfl⟩))
  have aux_sym_10412 := (a'.mul mU).mul a
  obtain ⟨X, aux_sym_4936⟩ : ∃ X, X = E' * aux_decl_38 (aux_sym_3395 (u N)) * E := ⟨_, rfl⟩
  have aux_sym_1384 : aux_decl_38 (aux_sym_3395 (u N)) = E * X * E' := by simp only [aux_sym_4936, ← mul_assoc, i', one_mul]; rw [mul_assoc, i', mul_one]
  rw [← aux_sym_4936] at h_step_24557 aux_sym_10412
  have lc : ∀ Y : aux_sym_5046 D.n ℂ, E' * (E * Y) = Y := fun Y => by rw [← mul_assoc, i, one_mul]
  have x1 : ∀ x y, (t y).2 = 1 → (N : ℂ)⁻¹ * (X - 1) x y ∈ v.V := fun x y h => by
    have q : ∀ z, (aux_decl_38 P * E) z y = E z y := fun z => by
      simp only [mul_apply, aux_sym_801]
      exact congrFun (aux_sym_4184 _ (h ▸ ρ.tor (t y).1 : ρ.e ((t y).1, (t y).2) ∈ _)) z
    have := ((c1.q a').r a) x y
    rw [← mul_assoc, mul_assoc _ _ E, Matrix.smul_apply, mul_apply] at this
    simp only [q] at this
    rwa [← mul_apply, mul_sub, sub_mul, ← aux_sym_4936, mul_one, i] at this
  have aux_sym_9368 : AuxNs5577 v N (X - diagonal fun x => X x x) := fun x y => by
    by_cases n : x = y
    · simp [n]
    by_cases h : (t y).2 = 1
    · simpa [n] using x1 x y h
    have := (((c2 (t y).1).q a').r a) x y
    rw [aux_sym_8600, aux_sym_1384] at this
    simp only [mul_sub, sub_mul, mul_assoc, lc, i, mul_one, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, diagonal_apply_ne _ n,
      sub_zero, Function.comp] at this ⊢
    rw [mul_comm _ (X x y), ← mul_sub, ← smul_mul_assoc] at this
    refine aux_mem_lem_1664 (Eq.trans_le (Eq.symm ((map_mul ..).trans (mul_right_eq_self₀.2 (.inl ?_)))) (aux_sym_4613 this))
    have n' := t.injective.ne n
    generalize t x = x', t y = y' at *
    obtain ⟨τ, x'⟩ := x'
    obtain ⟨σ, y'⟩ := y'
    by_cases e : σ = τ <;> fin_cases x' <;> fin_cases y' <;> simp [e] at h n' ⊢ <;> norm_num [aux_sym_8753]
  have vK := (AuxNs133.mul (M := Eᵀ) (fun x y => a y x) aux_lem_10885).mul a
  have aux_sym_2124 : AuxNs133 v.V.toSubring (diagonal fun x => X x x) := fun x y => by rw [diagonal_apply]; split_ifs; exacts [aux_sym_10412 x x, zero_mem _]
  have aux_sym_9616 := (((aux_sym_10146.q (A := Eᵀ) fun x y => a y x).r a).aux_sym_60 ((AuxNs5577.r (X := (X - diagonal fun x => X x x)ᵀ) (fun x y => aux_sym_9368 y x) vK).r aux_sym_10412)).aux_sym_60
    (aux_sym_9368.q (aux_sym_2124.mul vK))
  rw [show Eᵀ * (_ - aux_sym_9261 D.L ℂ) * E = Xᵀ * (Eᵀ * aux_sym_9261 D.L ℂ * E) * X - Eᵀ * aux_sym_9261 D.L ℂ * E by
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, ← transpose_mul, aux_sym_1384]; simp only [mul_assoc, i, mul_one, transpose_mul],
    transpose_sub, diagonal_transpose] at aux_sym_9616
  have aux_sym_8706 : ∀ σ, (Eᵀ * aux_sym_9261 D.L ℂ * E) (t.symm (σ, 0)) (t.symm (σ, 2)) ≠ 0 := fun σ z => by
    refine mt (det_eq_zero_of_row_eq_zero (A := Eᵀ * aux_sym_9261 D.L ℂ * E) (t.symm (σ, 0))) (by
      simp [det_ne_zero_of_left_inverse i, det_ne_zero_lem_7 D.mem]) (t.symm.surjective.forall.2 fun ⟨τ, k⟩ => ?_)
    have := congrArg (fun Y => (Eᵀ * Y * E) (t.symm (σ, 0)) (t.symm (τ, k))) (aux_eq_zero_lem_1453 (L := D.L) (ρ.e (σ, 1)))
    simp only [mul_add, add_mul, ← mul_assoc, ← transpose_mul] at this
    rw [aux_sym_8600, mul_assoc _ E', mul_assoc _ _ E, mul_assoc _ _ E, mul_assoc _ E', i, mul_one, transpose_mul, diagonal_transpose, mul_assoc, ← mul_assoc Eᵀ,
      ← mul_assoc _ E] at this
    generalize Eᵀ * aux_sym_9261 D.L ℂ * E = K at *
    by_cases e : σ = τ <;> fin_cases k <;> first | simpa [e] using this | simpa [e] using z
  generalize Eᵀ * aux_sym_9261 D.L ℂ * E = K at *
  rw [show ∀ d : aux_sym_5046 D.n ℂ, Xᵀ * K * X - K - (Xᵀ - d) * K * X - d * K * (X - d) = d * K * d - K from fun d => by noncomm_ring] at aux_sym_9616
  obtain ⟨l, el⟩ : ∃ l : _ → ℂ, ∀ k, l k = X (t.symm k) (t.symm k) := ⟨_, fun _ => rfl⟩
  have aux_sym_647 : ∀ σ, (N : ℂ)⁻¹ * (l (σ, 0) * l (σ, 2) - 1) ∈ v.V := fun σ => by
    have := aux_sym_8706 σ
    refine Set.mem_of_eq_of_mem ?_ (mul_mem (aux_sym_9616 (t.symm (σ, 0)) (t.symm (σ, 2))) (aux_sym_10083 (t.symm (σ, 0)) (t.symm (σ, 2))))
    simp only [Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, ← el, smul_eq_mul]
    field_simp
  have lv : ∀ k, l k ∈ v.V := fun k => el k ▸ aux_sym_10412 _ _
  have aux_sym_6587 : ∀ σ, v.V.valuation (l (σ, 0)) = 1 := fun σ => (aux_sym_4613 (lv _)).eq_of_not_lt fun h =>
    (aux_sym_10448 (lv (σ, 2)) h).ne (by simpa using eq_of_complex_lem_717 (map_one _) (πs (aux_sym_647 σ)))
  choose k aux_sym_5336 aux_sym_5555 using fun σ => show ∃ k : ℕ, (0 < k ∧ k < 3) ∧ v.V.valuation (l (σ, 0) / k + 1) = 1 by
    by_cases h : v.V.valuation (l (σ, 0) + 1) < 1
    · exact ⟨2, by omega, Eq.trans (congrArg _ (by push_cast; ring)) (eq_of_complex_lem_717 (x := 2⁻¹) (by simp [aux_sym_8753]) (aux_sym_10448 (x := 2⁻¹) (aux_mem_lem_1664 (by simp [aux_sym_8753])) h))⟩
    · exact ⟨1, by omega, by simpa using (aux_sym_4613 (add_mem (lv _) (one_mem _))).eq_of_not_lt h⟩
  have aux_sym_5271 : ∀ σ, v.V.valuation (k σ) = 1 := fun σ => un _ (aux_sym_5336 σ).1 (by have := aux_sym_5336 σ; omega)
  obtain ⟨d, θ, μ, e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595⟩ := aux_sym_4423 (k ·) fun σ => ⟨natCast_mem _ _, aux_sym_5271 σ, Nat.cast_succ (R := ℂ) _ ▸ un _ (k σ).succ_pos (by have := aux_sym_5336 σ; omega)⟩
  obtain ⟨d', θ', μ', g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654⟩ := aux_sym_4423 (fun σ => l (σ, 0) / k σ) fun σ => ⟨div_mem (el _ ▸ h_step_24557 _ _) (natCast_mem _ _), by simp [aux_sym_6587, aux_sym_5271], aux_sym_5555 σ⟩
  have m1 : ∀ σ, v.V.valuation (μ' σ) = 1 := fun σ => by simpa using eq_of_complex_lem_717 (x := l (σ, 0) / k σ) (by simp [aux_sym_6587, aux_sym_5271]) (πs (aux_sym_1654 σ))
  have aux_sym_1112 : ∀ σ, (N : ℂ)⁻¹ * (μ σ * μ' σ - l (σ, 0)) ∈ v.V := fun σ => by
    have := ne_zero_of_complex_lem_94 (aux_sym_5271 σ)
    convert add_mem (mul_mem (aux_sym_6595 σ) (aux_mem_lem_1664 (m1 σ).le)) (mul_mem (aux_sym_1654 σ) (natCast_mem _ (k σ))) using 1
    field_simp; ring
  have z : AuxNs5577 v N (diagonal ((fun k => (μ k.1 * μ' k.1) ^ (1 - (k.2.1 : ℤ))) ∘ t) - diagonal fun x => X x x) := fun x y => by
    by_cases n : x = y
    swap
    · simp [n]
    obtain ⟨⟨σ, k⟩, rfl⟩ := t.symm.surjective y
    have aux_sym_9946 : v.V.valuation (μ σ * μ' σ) = 1 := by simpa using eq_of_complex_lem_717 (aux_sym_6587 σ) (πs (aux_sym_1112 σ))
    have := ne_zero_of_complex_lem_94 aux_sym_9946
    have aux_sym_3185 := aux_sym_1112 σ
    simp only [n, Matrix.smul_apply, Matrix.sub_apply, diagonal_apply_eq, Function.comp, t.apply_symm_apply, ← el, smul_eq_mul]
    generalize μ σ * μ' σ = y at *
    fin_cases k
    · simpa using aux_sym_3185
    · simpa [← el, ← mul_neg] using neg_mem (x1 (t.symm (σ, 1)) (t.symm (σ, 1)) (by simp))
    · refine Set.mem_of_eq_of_mem ?_ (neg_mem (mul_mem (add_mem (aux_sym_647 σ) (mul_mem aux_sym_3185 (lv (σ, 2)))) (aux_mem_lem_1664 (x := y⁻¹) (by simp [aux_sym_9946]))))
      norm_num; field_simp; ring
  have z' := ((z.aux_sym_60 aux_sym_9368).q a).r a'
  rw [sub_sub_sub_cancel_right, mul_sub, sub_mul, ← aux_sym_1384, ← dg (aux_decl_38 (θ * θ')) _ fun k => by
    rw [aux_eq_lem_12289, ← mulVec_mulVec, aux_sym_10718, mulVec_smul, aux_sym_755, smul_smul, mul_zpow, mul_comm]] at z'
  obtain ⟨c, c0, cp, B, eB⟩ := coprime_lt_of_prime_lem (v := v) hp (α := (p ^ j : ℚ)⁻¹ • (θ * θ' - aux_sym_3395 (u (p ^ j)))) (by
    have := (pj z').aux_sym_60 (aux_lem_32337 fin)
    rw [sub_sub_sub_cancel_right] at this
    exact fun x y => by simpa using this x y)
  refine ⟨d * d' * c, θ * θ', ((d * d' : ℕ) : ℤ) • B, (e1.mul_left g1).mul_left cp, mul_one (θ * θ') ▸ aux_lem_5129 (aux_lem_5129 e2 g2) (aux_lem_3587 c0),
    fun a m => by rw [← mulVec_mulVec, aux_sym_8244 a m, aux_sym_7858 a m], ?_⟩
  rw [aux_sym_7850, eB, smul_smul, smul_smul, smul_smul]
  have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  congr 1; push_cast; field_simp

end aux_sym_6671.aux_sym_9823.aux_sym_10149
