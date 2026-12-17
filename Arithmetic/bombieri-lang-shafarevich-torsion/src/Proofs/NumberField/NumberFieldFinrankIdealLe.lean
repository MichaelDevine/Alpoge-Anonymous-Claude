import Proofs.NumberField.NumberFieldFinrankLinearMap
import Proofs.NumberField.NumberFieldRingHomComplexEq4
import Proofs.NumberField.NumberFieldPadicFinrankLe
import Proofs.Finset.LogFinsetSumEq
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P.AuxNs297
open Module NumberField
open aux_sym_5167.aux_sym_6953 (AuxNs6036 AuxNs1953)

theorem aux_sym_9136 (he : aux_sym_3085.auxDef_260) (hk : aux_sym_3085.aux_sym_7685) : aux_decl_752 fun {g} _ W ε θ => ∀ (R : ℕ) (H : ℝ), aux_sym_7179 (aux_sym_1701.aux_sym_10744 4 ε θ) H → ∀ (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : AuxNs2092.K.aux_sym_6119 (Fin g) R → L), AuxNs4304.AuxNs352 i y (AuxNs4304.aux_sym_1156 R W) → Height.logHeight y ≤ finrank ℚ L * H := by
  intro g e W c ε θ aux_sym_5355 R H aux_sym_7230 L _ _ i y hy
  obtain ⟨κ, h_step_15108, hy⟩ := hy
  obtain ⟨j, hj⟩ := aux_sym_7540.ring_hom_aux e i
  have aux_sym_10726 : ∀ b : AuxNs2092.K.aux_sym_6119 (Fin g) R, AuxNs2092.K.aux_sym_283 b = aux_sym_1701.aux_sym_152 (aux_sym_1701.aux_sym_9366 b) := fun b =>
    Prod.ext (funext fun i => by simp [AuxNs2092.K.aux_sym_283, aux_sym_1701.aux_sym_152, aux_sym_1701.aux_sym_9366]) (funext fun i => by simp [AuxNs2092.K.aux_sym_283, aux_sym_1701.aux_sym_152, aux_sym_1701.aux_sym_9366])
  have eq : ∀ b, κ * i (y b) = AuxNs2092.K.aux_sym_4578 W (AuxNs2092.K.aux_sym_283 b) := fun b => (congrFun hy b).symm
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin (AuxNs2092.K.aux_sym_6119 (Fin g) R)
  have val : ∀ b, aux_sym_1701.aux_sym_10744 4 ε θ ((1 / 4 : ℚ) • aux_sym_1701.aux_sym_9366 (σ.symm (σ b))) 0 = 1 * θ (aux_sym_1701.aux_sym_9366 b) := fun b => by
    have p0 : aux_sym_1701.aux_sym_9366 (0 : AuxNs2092.K.aux_sym_6119 (Fin g) 4) = 0 := Prod.ext (funext fun i => by simp [aux_sym_1701.aux_sym_9366]) (funext fun i => by simp [aux_sym_1701.aux_sym_9366])
    have e0 : ε 0 = 1 := e.injective (by rw [aux_sym_5355.ex]; simp [AuxNs2092.K.ex])
    have e1 : (4 : ℕ) • (1 / 4 : ℚ) • aux_sym_1701.aux_sym_9366 b = aux_sym_1701.aux_sym_9366 b := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num
    have e2 : aux_sym_1701.aux_sym_4960 0 (aux_sym_1701.aux_sym_9366 b) = 0 := by simp [aux_sym_1701.aux_sym_4960]
    rw [σ.symm_apply_apply, aux_sym_1701.aux_sym_10744, p0, e1, add_zero, e2, e0]
  have hz : aux_sym_3085.ht (fun b : AuxNs2092.K.aux_sym_6119 (Fin g) R => θ (aux_sym_1701.aux_sym_9366 b)) ≤ H :=
    ((hk (Fin n × AuxNs2092.K.aux_sym_6119 (Fin g) 4) _ (fun p => aux_sym_1701.aux_sym_10744 4 ε θ ((1 / 4 : ℚ) • aux_sym_1701.aux_sym_9366 (σ.symm p.1)) p.2) fun b => θ (aux_sym_1701.aux_sym_9366 b)).2.2.2.2.2.1
      fun b => .inr ⟨(σ b, 0), 1, isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, one_pow 1⟩,
        (one_mul _).symm.trans ((val b).symm.trans (one_mul _).symm)⟩).trans (aux_sym_7230 n fun k => (1 / 4 : ℚ) • aux_sym_1701.aux_sym_9366 (σ.symm k))
  have hy' : aux_sym_3085.ht (j ∘ y) ≤ H := by
    rcases aux_sym_7540.aux_sym_187 e (y := j ∘ y) (z := fun b => θ (aux_sym_1701.aux_sym_9366 b)) (c := c) h_step_15108
      (fun b => by rw [Function.comp_apply, hj, eq, aux_sym_10726, aux_sym_5355.aux_sym_5344]; try ring) with q | q
    · exact ((hk _ _ (fun b : AuxNs2092.K.aux_sym_6119 (Fin g) R => θ (aux_sym_1701.aux_sym_9366 b)) (j ∘ y)).2.2.2.2.2.1 fun b => .inl (congrFun q b)).trans hz
    · exact ((hk _ _ (j ∘ y) (j ∘ y)).2.1 _ q).trans_le hz
  rw [he _ L j y] at hy'
  exact (div_le_iff₀' (Nat.cast_pos.2 finrank_pos)).1 hy'

theorem mono {K : aux_decl_563} [NumberField K] {A : AuxNs6036 K} {ω : AuxNs1953 K A.auxDef_212 A.dim} {H H' : ℝ} (l : H ≤ H')
    (h : aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs5120 K A ω H) : aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs5120 K A ω H' :=
  ⟨h.1.imp fun _ q => ⟨q.1, q.2.1, q.2.2.trans l⟩, fun 𝒩 n => (h.2 𝒩 n).imp fun _ q => ⟨q.1, q.2.1, q.2.2.trans l⟩⟩

end aux_sym_3085.P.AuxNs297

open Module NumberField aux_sym_3085.P.AuxNs297 in
theorem aux_sym_3085.P.rel (aux_sym_3791 : aux_sym_3085.algHomPrimeDef_4) (aux_sym_10188 : aux_sym_3085.numberFieldFinrankAlgHomDef_28) (aux_sym_3605 : aux_sym_3085.auxDef_5469) (aux_sym_5928 : aux_sym_3085.auxDef_10081) (aux_sym_4044 : aux_sym_3085.finrankDef_55) (aux_sym_8494 : aux_sym_3085.finrankIdealLogDef_8) (aux_sym_5253 : aux_sym_3085.auxDef_4409) (can : aux_sym_3085.auxDef_11640)
    (reg : aux_sym_3085.auxDef_9754) (aux_sym_9207 : aux_sym_3085.auxDef_5270) (aux_sym_7488 : aux_sym_3085.auxDef_8356) (aux_sym_8963 : aux_sym_3085.auxDef_7813) (he : aux_sym_3085.auxDef_260) (hk : aux_sym_3085.aux_sym_7685) (aux_sym_8060 : aux_sym_3085.auxDef_2992) (aux_sym_8571 : aux_sym_3085.auxDef_13442)
    (fd : AuxNs4304.AuxNs108.auxDef_3114) : aux_sym_3085.auxDef_3761 := by
  intro h_step_29661 aux_sym_10411 K _ A m c aux_sym_6713
  obtain ⟨s, z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_sym_3791 K A m c
  have := s.fd.1
  have : NumberField s.k := ⟨⟩
  have d0 : 0 < finrank ℚ K := finrank_pos
  have gp := Nat.pos_of_ne_zero aux_sym_6713
  have M0 : 0 < aux_sym_326 (8 * A.dim) := Nat.mul_pos four_pos (Nat.factorial_pos _)
  obtain ⟨⟨f, free⟩, dep⟩ := @fd s.e.toAlgebra _ _ s.k _ z aux_sym_619 M0.ne' dvd_rfl
  obtain ⟨n, n0, ln, law, aux_sym_2835⟩ := @aux_sym_3605 s.e.toAlgebra _ _ s.k _ z aux_sym_619 M0.ne' dvd_rfl f free
  have rep := z.aux_sym_8965
  rw [aux_sym_7014] at free dep law aux_sym_2835 rep
  obtain ⟨aux_sym_3836⟩ := aux_sym_5928 K A m c s f n n0 free dep law aux_sym_2835
  obtain ⟨-, T, _, x, τ, ρ, pt⟩ := aux_sym_8060 _ s.e s.W s.κ s.ε s.θ s.aux_sym_5355
  obtain ⟨Z, aux_sym_2778, y2, h_step_28263, aux_sym_9215, h_step_20990, h_step_31393, h_step_34923, h_step_15348, h_step_10621⟩ := aux_sym_121 aux_sym_7488.1 aux_sym_7488.2.1 aux_sym_7488.2.2.1 aux_sym_7488.2.2.2.2.1 gp d0 s.fd.2
    (aux_sym_8571 K A m c s T x τ ρ pt aux_sym_6713).le.1 (aux_sym_9380.aux_sym_1197 A.dim) ((aux_sym_8963 A.dim).1 gp).2.1 ((aux_sym_8963 A.dim).2 _ d0)
  have last : ∀ t : ℝ, AuxNs48 {P | c.aux_decl_273 P ≤ t} → Poly.Over A (((2 * finrank ℚ K) ^ ack 32 A.dim : ℕ) * t) := fun t G => by
    obtain ⟨a1, J⟩ := aux_sym_4044 K A m c s aux_sym_6713 t G
    rw [show (2 * finrank ℚ K : ℝ) ^ ack 11 A.dim = ((2 * finrank ℚ K) ^ ack 11 A.dim : ℕ) by push_cast; rfl] at a1 J
    have t0 : 0 ≤ t := le_of_not_gt fun h =>
      absurd (a1.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.le)) (not_le.2 one_pos)
    obtain ⟨S, g1, g2⟩ := aux_sym_8494 K A m c s aux_sym_6713 t _ t0 G J
    have aux_sym_10535 : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 K), 0 < Ideal.absNorm w.asIdeal := fun w =>
      Nat.pos_of_ne_zero fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    have aux_sym_7769 := aux_sym_10188 K s.k (aux_sym_326 (8 * A.dim) * ∏ w ∈ S, Ideal.absNorm w.asIdeal) s.le (Nat.mul_pos M0 (Finset.prod_pos fun w _ => aux_sym_10535 w))
      fun w γ hw hγ ⟨p, hp, e, h1, h2⟩ => by
        obtain ⟨v, v1, v2, v3⟩ := aux_sym_9380.aux_sym_734 e
        have h_step_35127 : w ∉ S := fun q => hw (w.asIdeal.mem_of_dvd (Nat.cast_dvd_cast
          ((Finset.dvd_prod_of_mem (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => Ideal.absNorm w.asIdeal) q).mul_left _))
          (Ideal.absNorm_mem _))
        have nd : ∀ n : ℕ, (n : 𝓞 K) ∉ w.asIdeal → ¬ p ∣ n := fun n a d => a ((h1 _).2 (by simpa using (v3 n).1 d))
        have aux_sym_9054 : ∀ n : ℕ, ¬ p ∣ n → (n : 𝓞 K) ∉ w.asIdeal := fun n a q => by
          have aux_sym_1323 : ‖e n‖ < 1 := by simpa using (h1 _).1 q
          rw [← v2, (v3 n).2 a] at aux_sym_1323
          exact lt_irrefl _ aux_sym_1323
        exact aux_sym_2634 (aux_sym_7594 le_rfl (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) hγ)) p hp.out (fun q => nd _ hw (q.mul_right _))
          (fun n P a b => g1 w h_step_35127 γ hγ ⟨p, hp, e, h1, h2⟩ n P (aux_sym_9054 n a) b) fun n ζ a b =>
            aux_sym_6651 v v1 ((v3 n).2 a) (η := γ ζ) b (by rw [← map_pow, b, map_one]) fun q => by
              rw [v2] at q ⊢
              exact h2 ζ q
    refine ⟨a1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.mul_pos two_pos d0)
      (ack_mono_left A.dim (by norm_num : 11 ≤ 32)))) t0), fun ω r => mono ?_
        (@h_step_29661 s.e.toAlgebra K s.k _ _ A _ _ _ _ _ _ n aux_sym_3836 aux_sym_6713 ω _ r (aux_sym_5253 K A m c s aux_sym_6713 _ J ω r))⟩
    exact fin aux_sym_2778 y2 h_step_28263 aux_sym_9215 h_step_20990 h_step_31393 h_step_34923 h_step_15348 h_step_10621 t0 a1 g2 (aux_lem_27811 S (fun w => Ideal.absNorm w.asIdeal) aux_sym_10535 M0) aux_sym_7769
      (aux_sym_9136 he hk _ s.e s.W s.κ s.ε s.θ s.aux_sym_5355 _ _ J s.k z.i z.y rep) ln
  refine ⟨fun P G => last _ (aux_sym_9207 K A _ _ 1 one_ne_zero (fun P' h => ?_) G), last, fun r P l G => ?_⟩
  · rw [one_smul, Set.mem_singleton_iff.1 h]
    exact AddSubgroup.subset_closure (le_refl (c.aux_decl_273 P))
  · obtain ⟨-, t, N, aux_sym_3759, b, h⟩ := reg _ c.aux_decl_273 _ r P (can K A m c s).1.2 (Nat.pow_pos (Nat.mul_pos two_pos d0)) (aux_sym_10411 K A m c).1 l
    obtain ⟨aux_sym_9003, aux_sym_6212⟩ := last t (aux_sym_9207 K A _ _ N aux_sym_3759 (by
      rintro _ ⟨i, rfl⟩
      exact h i) G)
    exact ⟨aux_sym_9003.trans b, fun ω q => mono b (aux_sym_6212 ω q)⟩
