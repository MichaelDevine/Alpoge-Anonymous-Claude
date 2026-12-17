module
public import Proofs.WittVector.WittNumberFieldPlace
public import Proofs.WittVector.WittMvpolyPolyEq24

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.aux_sym_286 aux_sym_5167.V.AuxNs272
  aux_sym_5167.V.aux_sym_7037.AuxNs207.WittMvpolyNs22
open aux_sym_5167.aux_sym_10678.Core (AuxNs400 AuxNs4661)

private theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem aux_le_lem_3452 {G G' : ℕ → ℕ} (h : Lift G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  set b := g + n + t
  have hG := h.1
  have hb : n * t ≤ G b := by
    have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : n * t ≤ (b + 2) ^ 2 := by
      have : n ≤ b + 2 := by omega
      have : t ≤ b + 2 := by omega
      nlinarith
    exact h3.trans (h2.trans (hG.2 b))
  have h_step_16038 : N ≤ G b := hN.trans (hG.1 (by omega))
  have hsq : G b * G b ≤ G^[2] b := by
    have h2 : (G b + 2) ^ 2 ≤ (G b + 2) ^ (G b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have : G b * G b ≤ (G b + 2) ^ 2 := by nlinarith
    simpa using this.trans (h2.trans (hG.2 (G b)))
  have aux_sym_6565 : G^[2] b ≤ G^[99] b :=
    Function.monotone_iterate_of_id_le (fun x => aux_sym_5016 hG x) (by norm_num : 2 ≤ 99) b
  calc n * N * t = N * (n * t) := by ring
    _ ≤ G b * G b := Nat.mul_le_mul h_step_16038 hb
    _ ≤ G' b := hsq.trans (aux_sym_6565.trans (h.2 b))

theorem aux_lem_26563 : AuxNs5293 := by
  intro clear G G' hGG' aux_sym_5997 γ Φ B _ _ _ s 𝓜 I g aux_sym_6193 hcomp aux_sym_7917 n t hn
  obtain ⟨N, h_step_41074, hN⟩ := aux_sym_5997 γ Φ B s 𝓜 I g aux_sym_6193 hcomp aux_sym_7917
  refine ⟨n * N * t, aux_le_lem_3452 hGG' h_step_41074, fun p _ c hc κ l E k Q R hR hF J aux_sym_5952 => ?_⟩
  obtain ⟨ρ, hρ, h_step_45035⟩ := hN p (aux_sym_1256.aux_sym_7932 p) n (t + 1) c hn hc
  have hG := mem_of_coeff_lem_9 𝓜 (κ := κ) hn (N : ℝ) ρ (fun f j hj J => (hρ f j hj).2 J) l E k R hR
  have hH : ∀ a, ((coeffDef_25 p 𝓜 κ n l E ρ R).coeff J).coeff a ∈
        submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 ((N * t : ℕ) : ℝ) ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < aux_sym_8158 p a →
        ((coeffDef_25 p 𝓜 κ n l E ρ R).coeff J).coeff a = 0) :=
    fun a => ⟨aux_sym_6919.2 fun b hb => ((aux_sym_6919.1 (hG J a).1) b hb).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_left aux_sym_5952 (Nat.cast_nonneg N)), (hG J a).2⟩
  obtain ⟨R', h_step_27039, h_step_34919⟩ := witt_coeff_eq_lem_32 (𝓜 := 𝓜) (κ := κ) clear hn (N * t) k _ hH
  refine ⟨R', by rwa [← Nat.mul_assoc] at h_step_27039, ?_⟩
  intro S _ _ T Θ v u c' h1 h2 h3
  have hc' : ∀ g, wittRingHomAlgHomDef_3 p S s n t (c' g) =
      WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (auxDef_5165 p S s n t)) (c g) := fun g => by
    ext j
    simp only [wittRingHomAlgHomDef_3, c', WittVector.map_coeff]
    exact (IsScalarTower.algebraMap_apply (aux_sym_1256.aux_sym_7932 p) S (auxDef_5165 p S s n t) _).symm
  have aux_sym_2202 := aux_lem_30006 𝓜 (wittRingHomAlgHomDef_3 p S s n t) (c := c') ⟨h1, h2, h3⟩
  simp only [hc'] at aux_sym_2202
  have h_step_21398 : ∀ J' : aux_sym_87 fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ aux_sym_377 p 1 J' →
      ev (aux_sym_1256.aux_sym_7932 p) _ (idealDef_65 p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
    rw [mvpoly_ideal_lem_23, map_monomial, map_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
  obtain ⟨aux_sym_2771, v', h_step_32494, hv'⟩ := h_step_45035 (auxDef_5165 p S s n t) (fun i => wittRingHomAlgHomDef_3 p S s n t (T i))
    (idealDef_65 p S s n t) (wittRingHomAlgHomDef_3 p S s n t Θ) (fun f => wittRingHomAlgHomDef_3 p S s n t (v f)) aux_sym_2202 h_step_21398
  have aux_sym_4336 := hF (auxDef_5165 p S s n t)
    ((fun i => wittRingHomAlgHomDef_3 p S s n t (T i)) + idealDef_65 p S s n t) aux_sym_2771 v'
    (fun b => Units.map (wittRingHomAlgHomDef_3 p S s n t) (u b)) h_step_32494.1 h_step_32494.2.1 h_step_32494.2.2
  have hv'' : ∀ f, AuxNs4661 n (v' f) (((fun f => wittRingHomAlgHomDef_3 p S s n t (v f)) *
      wittCoeffEvalDef ρ (fun f => wittRingHomAlgHomDef_3 p S s n t (v f)) (idealDef_65 p S s n t)) f) := hv'
  have hg0 : (κ.aux_sym_5421 𝓜 l E v' (fun b => Units.map (wittRingHomAlgHomDef_3 p S s n t) (u b))).coeff 0 =
      algebraMap S _ ((κ.aux_sym_5421 𝓜 l E v u).coeff 0) *
        (κ.aux_sym_5421 𝓜 l E (wittCoeffEvalDef ρ (fun f => wittRingHomAlgHomDef_3 p S s n t (v f))
          (idealDef_65 p S s n t)) 1).coeff 0 := by
    have e : (κ.aux_sym_5421 𝓜 l E v' (fun b => Units.map (wittRingHomAlgHomDef_3 p S s n t) (u b))).coeff 0 =
        (κ.aux_sym_5421 𝓜 l E ((fun f => wittRingHomAlgHomDef_3 p S s n t (v f)) *
          wittCoeffEvalDef ρ (fun f => wittRingHomAlgHomDef_3 p S s n t (v f)) (idealDef_65 p S s n t))
          (fun b => Units.map (wittRingHomAlgHomDef_3 p S s n t) (u b))).coeff 0 := by
      rw [witt_coeff_eq_of_prime_lem_7, witt_coeff_eq_of_prime_lem_7, hv'' _ 0 hn, hv'' _ 0 hn]
    rw [e, aux_eq_lem_16485, eq_of_ring_hom_lem_78, WittVector.mul_coeff_zero, wittRingHomAlgHomDef_3, WittVector.map_coeff]
  have h_step_5677 : ev (aux_sym_1256.aux_sym_7932 p) _
      (κ.aux_sym_8097 𝓜 v' (fun b => Units.map (wittRingHomAlgHomDef_3 p S s n t) (u b))) R =
      ev (aux_sym_1256.aux_sym_7932 p) _ (fun i => wittRingHomAlgHomDef_3 p S s n t (κ.aux_sym_8097 𝓜 v u i) *
        κ.aux_sym_8097 𝓜 (wittCoeffEvalDef ρ (fun f => wittRingHomAlgHomDef_3 p S s n t (v f))
          (idealDef_65 p S s n t)) 1 i) R := by
    have h := aux_eq_lem_8218 (K := aux_sym_1256.aux_sym_7932 p) (dep := fun _ : AuxStruct14 Φ s => n)
      (fun i => witt_eq_of_prime_lem_4 𝓜 κ n (fun b => Units.map (wittRingHomAlgHomDef_3 p S s n t) (u b))
        (fun g => AuxNs5079.witt_coeff_iff_lem_4.2 (hv'' g)) i)
    rw [h, aux_lem_718, show κ.aux_sym_8097 𝓜 (fun f => wittRingHomAlgHomDef_3 p S s n t (v f))
        (fun b => Units.map (wittRingHomAlgHomDef_3 p S s n t) (u b)) =
        fun i => wittRingHomAlgHomDef_3 p S s n t (κ.aux_sym_8097 𝓜 v u i) from funext (eq_of_ring_hom_lem_64 𝓜 κ _ v u)]
    rfl
  have h_step_50876 : idealDef_59 𝓜 t κ v u (coeffDef_25 p 𝓜 κ n l E ρ R) =
      (κ.aux_sym_5421 𝓜 l E (wittCoeffEvalDef ρ (fun f => wittRingHomAlgHomDef_3 p S s n t (v f))
          (idealDef_65 p S s n t)) 1).coeff 0 ^ p ^ (n - 1) *
        ev (aux_sym_1256.aux_sym_7932 p) _ (fun i => wittRingHomAlgHomDef_3 p S s n t (κ.aux_sym_8097 𝓜 v u i) *
          κ.aux_sym_8097 𝓜 (wittCoeffEvalDef ρ (fun f => wittRingHomAlgHomDef_3 p S s n t (v f))
            (idealDef_65 p S s n t)) 1 i) R := by
    have hw : (fun f => WittVector.map
        (idealDef_59 (K := aux_sym_1256.aux_sym_7932 p) (n := n) 𝓜 t κ v u).toRingHom (auxDef_8061 p n ρ f)) =
        wittCoeffEvalDef ρ (fun f => wittRingHomAlgHomDef_3 p S s n t (v f)) (idealDef_65 p S s n t) :=
      funext fun f => witt_lem_21 𝓜 κ v u ρ f
    have h_step_44778 : (fun b => Units.map
        (WittVector.map (p := p) (idealDef_59 (K := aux_sym_1256.aux_sym_7932 p) (n := n) 𝓜 t κ v u).toRingHom :
          WittVector p (AuxStruct4 (AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Φ => n) fun _ : AuxStruct14 Φ s => n)
            fun _ : Fin s => n) →* WittVector p (auxDef_5165 p S s n t))
        ((1 : Bool → (WittVector p (AuxStruct4 (AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Φ => n)
          fun _ : AuxStruct14 Φ s => n) fun _ : Fin s => n))ˣ) b)) = 1 := funext fun b => by simp
    have e1 : idealDef_59 𝓜 t κ v u ((κ.aux_sym_5421 𝓜 l E (auxDef_8061 p n ρ) 1).coeff 0) =
        (WittVector.map (idealDef_59 (K := aux_sym_1256.aux_sym_7932 p) (n := n) 𝓜 t κ v u).toRingHom
          (κ.aux_sym_5421 𝓜 l E (auxDef_8061 p n ρ) 1)).coeff 0 :=
      (WittVector.map_coeff _ _ _).symm
    rw [coeffDef_25, map_mul, map_pow, e1, ← eq_of_ring_hom_lem_78, hw, h_step_44778, aux_eq_lem_16167]
    congr 1
    refine DFunLike.congr_fun
      (aux_eq_lem_8218 (K := aux_sym_1256.aux_sym_7932 p) (dep := fun _ : AuxStruct14 Φ s => n) fun i => ?_) R
    simp only [aux_sym_3628.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [witt_eq_lem_13, ← eq_of_ring_hom_lem_64 𝓜 κ
      (WittVector.map (idealDef_59 (K := aux_sym_1256.aux_sym_7932 p) (n := n) 𝓜 t κ v u).toRingHom)
      (auxDef_8061 p n ρ) 1, hw, h_step_44778]
  have hL : ev (aux_sym_1256.aux_sym_7932 p) _ ((fun i => wittRingHomAlgHomDef_3 p S s n t (T i)) + idealDef_65 p S s n t) Q =
      Ideal.Quotient.mk _ (ev (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_3628.map C T + aux_sym_3790 p _ S) Q) := by
    have e : (fun i => wittRingHomAlgHomDef_3 p S s n t (T i)) + idealDef_65 p S s n t =
        aux_sym_3628.map (Ideal.Quotient.mkₐ (aux_sym_1256.aux_sym_7932 p) (idealDef_51 p S s n t) :
          (AuxStruct4 S fun _ : Fin s => n) →+* auxDef_5165 p S s n t) (aux_sym_3628.map C T + aux_sym_3790 p _ S) := by
      rw [aux_sym_3628.eq_of_ring_hom_lem_9]
      congr 1
    rw [e, ← aux_eq_lem_16167, Ideal.Quotient.mkₐ_eq_mk]
  have h_step_3617 : (ev (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_3628.map C T + aux_sym_3790 p _ S) Q).coeff J =
      ev (aux_sym_1256.aux_sym_7932 p) _ T (D p _ J Q) := by
    classical
    rw [aux_decl_174 (aux_sym_3628.map C T) (aux_sym_3790 p _ S) Q (s := insert J (aux_sym_1175 p _ (aux_sym_1256.aux_sym_7932 p) Q).support)
      (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
    · rw [mvpoly_alg_hom_eq_lem_47, map_monomial, map_one, ring_hom_eq_lem_88, coeff_C_mul, coeff_monomial, ite_eq_left rfl,
        mul_one]
    · intro I _ hI
      rw [mvpoly_alg_hom_eq_lem_47, map_monomial, map_one, ring_hom_eq_lem_88, coeff_C_mul, coeff_monomial, ite_eq_right hI,
        mul_zero]
    · intro h
      exact absurd (Finset.mem_insert_self _ _) h
  have aux_sym_1068 : Ideal.Quotient.mk (idealDef_51 p S s n t)
      (ev (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_3628.map C T + aux_sym_3790 p _ S) Q) =
      Ideal.Quotient.mk _ (C ((κ.aux_sym_5421 𝓜 l E v u).coeff 0 ^ p ^ (n - 1)) *
        MvPolynomial.map (auxDef_4861 𝓜 n κ v u).toRingHom (coeffDef_25 p 𝓜 κ n l E ρ R)) := by
    rw [← hL, aux_sym_4336, hg0, h_step_5677, map_mul, ideal_alg_hom_lem, map_pow, mul_pow, mul_assoc]
    congr 1
    rw [← h_step_50876]
    rfl
  have hcoeff : ev (aux_sym_1256.aux_sym_7932 p) _ T (D p _ J Q) = (κ.aux_sym_5421 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
      aevalTower (ev (aux_sym_1256.aux_sym_7932 p) _ v) (fun x => (κ.aux_sym_8097 𝓜 v u x.1.1).coeff x.1.2)
        ((coeffDef_25 p 𝓜 κ n l E ρ R).coeff J) := by
    have := coeff_eq_of_ideal_lem_2 aux_sym_1068 aux_sym_5952
    rw [h_step_3617, coeff_C_mul, coeff_map] at this
    exact this
  have hh := (aux_sym_6193 (WittVector p S) c' T Θ v (of_mvpoly_ideal_lem_42 _ hc) h1 h2 h3).2.1 κ.top
  have hinv : (v κ.top).coeff 0 * (v (𝓜.inv κ.top)).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
  have aux_sym_5406 : (v κ.top ^ (n * N * t)).coeff 0 = (v κ.top).coeff 0 ^ (n * N * t) := by
    simp only [← WittVector.constantCoeff_apply, map_pow]
  have hab : ((v κ.top).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
      ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
    rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow, hinv,
      one_pow]
  rw [hcoeff, h_step_34919 S v u, aux_eq_lem_1183, WittVector.mul_coeff_zero, aux_sym_5406]
  linear_combination (-((κ.aux_sym_5421 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
    aevalTower (ev (aux_sym_1256.aux_sym_7932 p) _ v) (fun x => (κ.aux_sym_8097 𝓜 v u x.1.1).coeff x.1.2)
      ((coeffDef_25 p 𝓜 κ n l E ρ R).coeff J))) * hab

end aux_sym_5167.V.aux_sym_7037.AuxNs207
