import Proofs.Polynomial.PolyMatrixSubmoduleEq15

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix aux_sym_3199 Polynomial
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_822 aux_sym_9137 aux_sym_5808)
variable {D : AuxStruct54} {g : ℕ} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} {τ : aux_sym_3628 g} {i : AuxNs196 g ℚ}
  {c c₁ c₂ c₃ : aux_sym_8668 y U ρ i}

theorem aux_sym_2257 (l1 : aux_sym_9078.AuxNs382) (aux_sym_1247 : aux_sym_9078.AuxNs459) (red : aux_sym_9078.auxDef_12687) (s1 : aux_sym_9078.AuxNs238) (aux_sym_7098 : aux_sym_9078.aux_sym_9301) (aux_sym_9858 : aux_sym_9078.aux_sym_448) (aux_sym_4813 : aux_sym_9078.aux_sym_7618) (base : aux_sym_9078.auxDef_369)
    (a1 : aux_sym_9078.auxDef_7294) (aux_sym_3338 : aux_sym_9078.aux_sym_7320.auxDef_7556) (c2 : aux_sym_2859.auxDef_11752) (f1 : aux_sym_2859.aux_sym_5369) (aux_sym_4870 : auxDef_11765) (r1 : auxDef_8587) (aux_sym_8753 : auxDef_794) (aux_sym_8265 : cardDef_149) (gp : auxDef_144) (is : auxDef_388)
    (bp : aux_sym_4503) (S : aux_sym_10109) (aux_sym_4629 : aux_sym_6467 S) : finrankCardDef S := fun D g => by
  classical
  obtain ⟨m, aux_sym_8265⟩ := aux_sym_8265 D g
  dsimp only at aux_sym_8265
  generalize 4 * Fintype.card (aux_sym_6975 g) = G at aux_sym_8265
  obtain ⟨a, gp⟩ := gp D G
  obtain ⟨b, is⟩ := is D G
  obtain ⟨c, bp⟩ := bp D G
  obtain ⟨d, aux_sym_4629⟩ := aux_sym_4629 D G
  obtain ⟨e, aux_sym_1771⟩ := aux_decl_297 l1 aux_sym_1247 red s1 aux_sym_7098 aux_sym_9858 aux_sym_4813 G
  obtain ⟨f, fl⟩ := finrank_ring_hom_le_lem_4 l1 aux_sym_1247 base a1 aux_sym_3338 c2 f1 G
  obtain ⟨C, hC⟩ : ∃ C, C = f * d * b * (c + 1) ^ (a.factorial * m).primeFactors.card * (2 * c.factorial) ^ e := ⟨_, rfl⟩
  refine ⟨G + m + (c + 1) + (e + C), fun y k U N ρ τ i r hk un cr aux_sym_9054 => ?_⟩
  have m0 : 0 < m := let ⟨_, _, _, h, _⟩ := aux_sym_8265 y U ρ τ i un 1 one_pos; h.pos
  have M0 := mul_pos (mul_pos a.factorial_pos m0) aux_sym_9054.1
  obtain ⟨ρ, τ, i, h, h_step_3123⟩ := aux_sym_8265 y U ρ τ i un _ M0
  have z := (r1 D G).choose_spec y U ρ τ i h.un
  obtain ⟨k₁, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_4629⟩ := aux_sym_4629 y U ρ τ i h.un k hk
  obtain ⟨F, hF⟩ := is y U ρ τ i h.un
  choose F' hF' using fun l : (a.factorial * m * N).primeFactors =>
    (@bp y U ρ τ i m _ h l ⟨Nat.prime_of_mem_primeFactors l.2⟩ (Nat.dvd_of_mem_primeFactors l.2)).1
  obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := Nat.exists_infinite_primes (a.factorial * m * N + 1)
  have := Fact.mk aux_sym_1492
  obtain ⟨T, t1, t2⟩ := aux_sym_4293 (fun _ => True) (fun x v => (F x, fun l => F' l x) = v) (fun x t => ∃ γ : aux_sym_9078.aux_sym_5458 G, aux_sym_9078.aux_sym_47 γ.1 x.τ = t)
    (P := fun _ => True) ⟨.univ, le_rfl, fun v _ => Finset.mem_univ v⟩ (fun x _ => ⟨_, trivial, rfl⟩) fun c₁ _ _ p =>
      (aux_sym_1771 _ (mul_pos c.factorial_pos (mul_pos two_pos cr.1)) _ c₁.re.2.1).imp fun T t => ⟨t.1, fun c₂ s => by
        obtain ⟨s, s'⟩ := Prod.ext_iff.1 (p.trans s.2.symm)
        obtain ⟨⟨u, u1⟩, h_step_19389⟩ := hF _ _ s
        obtain ⟨γ, w⟩ := t.2 _ c₂.re.2.1 ⟨aux_sym_5892 c₁ c₂ ℚ, ⟨u, u1, u.isUnit⟩, h_step_19389, fun T aux_sym_4812 => by
          obtain ⟨φ, p, -⟩ := gp y U ρ τ i m _ N h aux_sym_9054 c₁ c₂ q (Nat.not_dvd_of_pos_of_lt M0 aux_sym_1323) T aux_sym_4812
          refine ⟨φ, p.1, of_matrix_prime_lem_6 fun l hl => (em (l ∣ a.factorial * m * N)).elim (fun v => (bp y U ρ τ i m _ h l v).2 _
            ((aux_sym_8753 D G).choose_spec y U ρ τ i h.un r (h_step_3123 r cr)) c₁ c₂ T φ (hF' ⟨l, Nat.mem_primeFactors.2 ⟨hl.1, v, M0.ne'⟩⟩ _ _
              (congrFun s' _) ⟨u, u1⟩) aux_sym_4812 p) fun v => ?_, fun ψ v => p.2 _ (AuxNs1221.aux_sym_92 z v)⟩
          obtain ⟨φ', p', w⟩ := gp y U ρ τ i m _ N h aux_sym_9054 c₁ c₂ l v T aux_sym_4812
          have o : AuxNs1221 c₁ c₂ (φ - φ') := (aux_sym_5892 c₁ c₂ ℚ).sub_mem p.1 p'.1
          rw [sub_eq_zero.1 (aux_lem_30062 ((eq_zero_of_matrix_trace_lem_3 ((l1 G).1 _ c₁.re.2.1).2.2.1 ((l1 G).1 _ c₂.re.2.1).2.2.1
            (aux_eq_lem_6915 l1 c₁.re.2.1 c₂.re.2.1 (h_step_19389 _ o)) (by
              rw [← aux_eq_lem_12815, ← map_mul, trace_eq_of_matrix_lem, mul_sub, trace_sub, p.2 _ (o.aux_sym_92 z), p'.2 _ (o.aux_sym_92 z), sub_self,
                Rat.cast_zero])).trans (map_zero _).symm)), aux_eq_lem_9471, Rat.cast_natCast]
          exact aux_lem_15538 (natCast_mem _ _) w⟩
        exact ⟨_, w, γ, rfl⟩⟩
  obtain ⟨k', aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151⟩ := fl k₁ τ T aux_sym_5555 fun σ s => by
    obtain ⟨x, v, w⟩ := aux_sym_4629 σ s
    obtain ⟨_, p, γ, rfl⟩ := t2 x trivial
    exact ⟨_, v, γ, w, p⟩
  refine ⟨G, by omega, ρ, τ, i, k', h.un, aux_sym_5336.trans aux_sym_7167, aux_sym_4350, aux_sym_725.trans ?_, fun x p => ?_,
    fun σ u s w => (aux_sym_5151 σ s).imp fun v p => ⟨p.1, p.2, aux_sym_4870 S D G U ρ σ y u τ v h.un.1 w p.1 p.2⟩⟩
  swap
  · obtain ⟨n, hn⟩ := Nat.dvd_factorial m0 (show m ≤ G + m + (c + 1) + (e + C) by omega)
    refine (of_matrix_prime_lem_6 fun l _ => ?_).ex
    rw [aux_eq_lem_9471, Rat.cast_natCast, hn, mul_comm m, Nat.cast_mul, mul_smul]
    exact aux_lem_15538 (natCast_mem _ n) (h.int l _ (.inr ⟨_, ⟨Submodule.subset_span ⟨_, p, rfl⟩, fun j => by
      simp only [aux_sym_7755, Rat.cast_intCast]; exact intCast_mem _ _⟩, congrArg _ (aux_eq_lem_6151 ρ _ _)⟩))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Fintype.card_coe,
    Nat.primeFactors_mul (mul_pos a.factorial_pos m0).ne' aux_sym_9054.1.ne'] at t1
  have : C ≤ (r + 2) ^ C := (Nat.lt_pow_self (by omega)).le
  calc _ ≤ f * (d * Module.finrank ℚ k) * (b * (c + 1) ^ ((a.factorial * m).primeFactors.card + N.primeFactors.card) *
        (2 * c.factorial * (r + 2)) ^ e) := by
        gcongr
        refine t1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left c.le_succ _).trans
          (Nat.pow_le_pow_right c.succ_pos (Finset.card_union_le _ _)))) (Nat.pow_le_pow_left ?_ _))
        nlinarith [c.factorial_pos]
    _ = Module.finrank ℚ k * (c + 1) ^ N.primeFactors.card * ((r + 2) ^ e * C) := by rw [hC, mul_pow _ (r + 2)]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ((Nat.mul_le_mul_left _ this).trans
        ((pow_add (r + 2) e C).ge.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))))

end aux_sym_6671.aux_sym_4958
