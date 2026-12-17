import Proofs.WittVector.WittMvpolyIdealEq4

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_9190.AuxNs272
  aux_sym_9190.AuxNs272.AuxNs827 aux_sym_9190.AuxNs272.AuxNs140
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open WittMvpolyNs17

private theorem aux_le_lem_10198 {a : ℕ} {G G' : ℕ → ℕ} (h : AuxNs57 a G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  obtain ⟨⟨hmono, h_step_19720⟩, aux_sym_6565⟩ := h
  have hsq : ∀ y, y * y ≤ G y := fun y => by
    have h1 : y * y ≤ (a + y + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (a + y + 2) ^ 2 ≤ (a + y + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num : 2 ≤ 10 ^ 2)
          (Nat.pow_le_pow_left (by omega) 2))
    exact h1.trans (h2.trans (h_step_19720 y))
  have aux_sym_8526 : id ≤ G := fun y => (Nat.le_mul_self y).trans (hsq y)
  have h1 : n * t ≤ G (g + n + t) :=
    (Nat.mul_le_mul (by omega : n ≤ g + n + t) (by omega : t ≤ g + n + t)).trans (hsq _)
  have h2 : N ≤ G (g + n + t) := hN.trans (hmono (by omega))
  have h4 : G (G (g + n + t)) ≤ G^[9] (g + n + t) := by
    rw [show G^[9] (g + n + t) = G^[7] (G^[2] (g + n + t)) by rw [← Function.iterate_add_apply]]
    exact Function.id_le_iterate_of_id_le aux_sym_8526 7 (G^[2] (g + n + t))
  calc n * N * t = (n * t) * N := by ring
    _ ≤ G (g + n + t) * G (g + n + t) := Nat.mul_le_mul h1 h2
    _ ≤ G (G (g + n + t)) := hsq _
    _ ≤ G^[9] (g + n + t) := h4
    _ ≤ G' (g + n + t) := aux_sym_6565 _

section Shift
variable {p : ℕ} [Fact p.Prime] {s n t : ℕ} {S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S]

private theorem aux_lem_23388 (T : aux_sym_3628 p (Fin s) S) (N : AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n) :
    ev (aux_sym_7932 p) _
        ((fun i => AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t (T i)) + AuxNs272.AuxNs827.idealDef_65 p S
            s n t) N =
      Ideal.Quotient.mk _ (ev (aux_sym_7932 p) _ (aux_sym_3628.map C T + aux_sym_3790 p _ S) N) := by
  have e : (fun i => AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t (T i)) + AuxNs272.AuxNs827.idealDef_65 p
      S s n t =
      aux_sym_3628.map (Ideal.Quotient.mkₐ (aux_sym_7932 p) (AuxNs272.AuxNs827.idealDef_51 p S s n t) :
        (AuxStruct4 S fun _ : Fin s => n) →+* AuxNs272.AuxNs827.auxDef_5165 p S s n t)
            (aux_sym_3628.map C T + aux_sym_3790 p _ S) := by
    rw [aux_sym_3628.eq_of_ring_hom_lem_9]
    congr 1
  rw [e, ← aux_eq_lem_16167, Ideal.Quotient.mkₐ_eq_mk]

private theorem coeff_eq_lem_190 (T : aux_sym_3628 p (Fin s) S) (N : AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n)
    (J : aux_sym_87 fun _ : Fin s => n) :
    (ev (aux_sym_7932 p) _ (aux_sym_3628.map C T + aux_sym_3790 p _ S) N).coeff J = ev (aux_sym_7932 p) _ T (D p _ J N) := by
  classical
  rw [aux_decl_174 (aux_sym_3628.map C T) (aux_sym_3790 p _ S) N (s := insert J (aux_sym_1175 p _ (aux_sym_7932 p) N).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
  · rw [AuxNs272.AuxNs827.mvpoly_alg_hom_eq_lem_47, map_monomial, map_one, AuxNs272.AuxNs827.ring_hom_eq_lem_88,
      coeff_C_mul, coeff_monomial]
    simp
  · intro I _ hI
    rw [AuxNs272.AuxNs827.mvpoly_alg_hom_eq_lem_47, map_monomial, map_one, AuxNs272.AuxNs827.ring_hom_eq_lem_88,
        coeff_C_mul, coeff_monomial]
    simp [hI]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h
end Shift

theorem aux_lem_29352 : auxDef_2209 := by
  intro clear a G G' aux_sym_5024 aux_sym_5997 γ Φ _ _ s 𝓜 I n t g hvalid hn
  obtain ⟨aux_sym_6193, hcomp, aux_sym_7917⟩ := hvalid
  obtain ⟨N, h_step_41074, hN⟩ := aux_sym_5997 γ Φ Unit s 𝓜 I g aux_sym_6193 hcomp aux_sym_7917
  refine ⟨n * N * t, aux_le_lem_10198 aux_sym_5024 h_step_41074, fun p _ c hc => ?_⟩
  obtain ⟨ρ, hρ, h_step_45035⟩ := hN p (aux_sym_7932 p) n (t + 1) c hn hc
  have h_step_39170 : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 ((N : ℝ) * aux_sym_377 p 1 J) :=
    fun f j hj J => (hρ f j hj).2 J
  have h_step_7919 : ∀ (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] (T : aux_sym_3628 p (Fin s) S)
      (Θ : WittVector p S)
      (v : aux_sym_3628 p Φ S), AuxNs2342 𝓜 p c T Θ v → ∃ (aux_sym_2771 : WittVector p (AuxNs272.AuxNs827.auxDef_5165 p S
          s n t))
        (v' : aux_sym_3628 p Φ (AuxNs272.AuxNs827.auxDef_5165 p S s n t)),
        AuxNs2342 𝓜 p c
            ((fun i => AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t (T i)) + AuxNs272.AuxNs827.idealDef_65
                p S s n t) aux_sym_2771 v' ∧
        ∀ g, aux_sym_8528.wittCoeffDef_15 n (v' g) (AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t (v g) *
          AuxNs272.AuxNs827.wittCoeffEvalDef ρ
              (fun g => AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t (v g))
                  (AuxNs272.AuxNs827.idealDef_65 p S s n t) g) := by
    intro S _ _ T Θ v aux_sym_2202
    have hc' : ∀ g, AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t (WittVector.map (algebraMap (aux_sym_7932 p) S) (c
        g)) =
        WittVector.map (algebraMap (aux_sym_7932 p) (AuxNs272.AuxNs827.auxDef_5165 p S s n t)) (c g) :=
            fun g => by
      ext j
      simp only [AuxNs272.AuxNs827.wittRingHomAlgHomDef_3, WittVector.map_coeff]
      exact (IsScalarTower.algebraMap_apply (aux_sym_7932 p) S (AuxNs272.AuxNs827.auxDef_5165 p S s n t)
          _).symm
    have h_step_10108 := AuxNs272.AuxNs827.aux_lem_30006 𝓜 (AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t) aux_sym_2202
    simp only [hc'] at h_step_10108
    have h_step_21398 : ∀ J' : aux_sym_87 fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ aux_sym_377 p 1 J' →
        ev (aux_sym_7932 p) _ (AuxNs272.AuxNs827.idealDef_65 p S s n t) (monomial J' 1) = 0 :=
            fun J' hJ' => by
      rw [AuxNs272.AuxNs827.mvpoly_ideal_lem_23, map_monomial, map_one]
      exact Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
    exact h_step_45035 (AuxNs272.AuxNs827.auxDef_5165 p S s n t)
        (fun i => AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t (T i))
      (AuxNs272.AuxNs827.idealDef_65 p S s n t) (AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t Θ)
          (fun f => AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t (v f)) h_step_10108 h_step_21398
  refine ⟨fun J P => auxDef_8631 p s n ρ J P, fun J aux_sym_5952 => ⟨fun k P hP => ?_, ?_, ?_⟩⟩
  · have h := aux_mem_lem_144 hn h_step_39170 J aux_sym_5952 hP
    refine aux_sym_6919.2 fun b hb => ((aux_sym_6919.1 h) b hb).trans ?_
    have hle : N * t ≤ n * N * t := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hn
    push_cast
    have hle' : ((N * t : ℕ) : ℝ) ≤ ((n * N * t : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hle'
    linarith
  · intro η ψ ζ _ _ 𝒞 b E k P hP f
    obtain ⟨R, hR, h_step_50592⟩ := hP f
    have hY := option_mem_of_coeff_lem (s := s) hn h_step_39170 𝒞 𝓜.inv b E f hR
    have hH : ∀ a, ((coeffOptionDef p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a ∈
        submoduleDef_45 p _ (aux_sym_7932 p) 1 ((N * t : ℕ) : ℝ) ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) <
                AuxNs272.AuxNs140.aux_sym_8158 p a →
          ((coeffOptionDef p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a = 0) :=
      fun a => ⟨aux_sym_6919.2 fun b hb => ((aux_sym_6919.1 (hY J a).1) b hb).trans (by
        push_cast
        exact mul_le_mul_of_nonneg_left aux_sym_5952 (Nat.cast_nonneg N)), (hY J a).2⟩
    obtain ⟨R', h_step_27039, h_step_34919⟩ := witt_coeff_eq_lem_24 clear hn 𝒞 𝓜.inv f (N * t) k _ hH
    refine ⟨R', by rwa [← Nat.mul_assoc] at h_step_27039, ?_⟩
    intro S _ _ T Θ v u aux_sym_2202
    obtain ⟨aux_sym_2771, v', h_step_32494, hv'⟩ := h_step_7919 S T Θ v aux_sym_2202
    have aux_sym_4336 := h_step_50592 (AuxNs272.AuxNs827.auxDef_5165 p S s n t) _ aux_sym_2771 v'
      (fun j => Units.map (AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t :
          WittVector p S →* WittVector p (AuxNs272.AuxNs827.auxDef_5165 p S s n t)) (u j)) h_step_32494
    rw [aux_eq_lem_4850 v hv', witt_alg_hom_of_option_lem hn 𝒞 𝓜.inv b E v u hv' f R, mvpoly_ideal_eq_lem_21,
      mvpoly_ideal_eq_lem_21, ← AuxNs272.AuxNs827.ideal_alg_hom_lem, ← map_mul] at aux_sym_4336
    have hcoeff := AuxNs272.AuxNs827.coeff_eq_of_ideal_lem_2 aux_sym_4336 aux_sym_5952
    rw [coeff_map, coeff_C_mul, coeff_map, RingHom.coe_coe, RingHom.coe_coe,
        aux_eq_lem_5167] at hcoeff
    have hh := (aux_sym_6193 (WittVector p S) _ T Θ v (AuxNs272.AuxNs827.of_mvpoly_ideal_lem_42 _ hc) aux_sym_2202.1 aux_sym_2202.2.1
        aux_sym_2202.2.2).2.1 f.2
    have hinv : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
    have aux_sym_5406 : (v f.2 ^ (n * N * t)).coeff 0 = (v f.2).coeff 0 ^ (n * N * t) := by
      simp only [← WittVector.constantCoeff_apply, map_pow]
    have hab : ((v f.2).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
        ((v (𝓜.inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
      rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow,
          hinv, one_pow]
    change ev (aux_sym_7932 p) _ v (auxDef_11622 p Φ n _) = _
    rw [hcoeff, aux_sym_530, h_step_34919 S v u, aux_eq_lem_701, WittVector.mul_coeff_zero, aux_sym_5406]
    linear_combination (-((𝒞.auxDef_10592 b E v u f).coeff 0 ^ p ^ (n - 1) *
      algHomCoeffDef_4 n v (𝒞.optionDef_88 𝓜.inv v u f)
          ((coeffOptionDef p s n 𝒞 𝓜.inv b E ρ f R).coeff J))) * hab
  · intro aux_sym_9563 P P' aux_sym_8200 S _ _ T Θ v aux_sym_2202
    obtain ⟨aux_sym_2771, v', h_step_32494, hv'⟩ := h_step_7919 S T Θ v aux_sym_2202
    have h := aux_sym_8200 _ _ aux_sym_2771 v' h_step_32494
    rw [aux_eq_lem_4850 v hv', aux_eq_lem_4850 v hv', ← map_mul, aux_lem_23388, mvpoly_ideal_eq_lem_21] at h
    have hcoeff := AuxNs272.AuxNs827.coeff_eq_of_ideal_lem_2 h aux_sym_5952
    rw [coeff_eq_lem_190, coeff_map, coeff_mul, map_sum] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, RingHom.coe_coe, aux_eq_lem_5167, aux_eq_lem_5167]
    rfl

end aux_sym_4781.aux_sym_9190.AuxNs896
