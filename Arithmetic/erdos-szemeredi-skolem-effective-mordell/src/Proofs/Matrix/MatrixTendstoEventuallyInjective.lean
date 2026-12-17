module

public import Proofs.Finset.LogFinsetCardIff
public import Proofs.Matrix.MatrixTendstoEventually2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1256
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset auxDef_9505} {j : ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem aux_lem_12168 (s : aux_sym_10109 auxDef_9505 ρ κ) (I : Finset auxDef_9505) (E : Finset ℝ) (j : ℕ) :
    Function.Injective fun u : ρ × κ × aux_sym_8238 I j => aux_sym_3773 s I E j u.1 u.2.1 u.2.2 := by
  rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrFun h (.inl false))
  obtain ⟨h3, -⟩ := Prod.ext_iff.1 (congrFun h (.inl true))
  rw [show i = i' from Sum.inl.inj h1, show ω = ω' from aux_sym_8238.aux_injective_lem_363 h2, show r = r' from Sum.inr.inj h3]

def aux_sym_3600 (s : aux_sym_10109 auxDef_9505 ρ κ) (I : Finset auxDef_9505) (E : Finset ℝ) (j : ℕ) : AuxNs160 (finsetDef_450 E) where
  U := ρ × κ × aux_sym_8238 I j
  X := finsetDef_84 ρ κ I j
  c u := s.v u.1 u.2.1
  l u := aux_sym_3773 s I E j u.1 u.2.1 u.2.2
  inj := aux_lem_12168 s I E j

theorem aux_lem_32575 (φ : AuxNs2581 (finsetDef_450 E)) (s : aux_sym_10109 auxDef_9505 ρ κ) :
    (aux_sym_3600 s I E j).val φ (.inl false) (aux_sym_2735 s I E j (.inl false)) = φ.auxDef_2674 (aux_sym_2084 s I E j) (aux_sym_2735 s I E j) := by
  have h1 : (aux_sym_3600 s I E j).aux_sym_4751 = aux_sym_2084 s I E j := funext fun z => by
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun r _ => (Fintype.sum_prod_type _).trans ?_)
    exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ => aux_lem_8135 Iff.rfl
  refine congrArg₂ φ.auxDef_2674 h1 (funext₂ fun p a => ?_)
  rcases p with (_ | _) | _ <;> simp [aux_sym_2735]

def aux_sym_4967 (φ : AuxNs2581 (finsetDef_450 E)) (v : Matrix ρ κ ℤ) (s' : aux_sym_10109 auxDef_9505 ρ' κ') (I : Finset auxDef_9505) (j : ℕ)
    (h : (∃ r i, v r i ≠ 0) ∨ ∃ u, (aux_sym_3600 s' I E j).c u ≠ 0) : aux_sym_190 ρ κ E :=
  ⟨φ, v, aux_sym_3600 s' I E j, aux_sym_2735 s' I E j (.inl false), h⟩

theorem aux_lem_27698 (φ : AuxNs2581 (finsetDef_450 E)) (s : aux_sym_10109 auxDef_9505 ρ κ) (s' : aux_sym_10109 auxDef_9505 ρ' κ') (hj : #I ≤ j)
    (h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (aux_sym_3600 s' I E j).c u ≠ 0) :
    φ.auxDef_2674 (aux_sym_2084 (s.aux_sym_39 s') I E j) (aux_sym_2735 (s.aux_sym_39 s') I E j) =
      (aux_sym_4967 φ s.v s' I j h).auxDef_140 (finsetDef_299 s.x I E j) fun i => s.β i - integralFinsetDef_2 (s.x i) I j := by
  have := aux_sym_8238.aux_nonempty_lem hj
  rw [← aux_lem_32575]
  refine (AuxNs160.aux_eq_lem_5199 (N := aux_sym_3600 (s.aux_sym_39 s') I E j) (N' := (aux_sym_4967 φ s.v s' I j h).aux_sym_10171 (finsetDef_299 s.x I E j))
    φ _ (Sum.elim (fun u => (.inl u.1, .inl u.2.1, u.2.2)) fun u => (.inr u.1, .inr u.2.1, u.2.2))
    ?_ ?_ ?_ (aux_sym_190.aux_sym_8499 ..) ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨.inl (r, i, ω), rfl⟩ hu
    · exact Int.cast_zero
    · exact Int.cast_zero
    · exact absurd ⟨.inr (r, i, ω), rfl⟩ hu
  · rintro (_ | _) <;> rfl
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) (⟨r', i', ω'⟩ | ⟨r', i', ω'⟩) p
    · refine Prod.ext_iff.trans (Iff.trans ?_ (aux_sym_190.aux_iff_lem_644 ..).symm)
      rcases p with (_ | _) | a
      · exact and_congr (by simp [aux_sym_3600, aux_sym_3773, aux_sym_204]) aux_sym_8238.aux_injective_lem_363.eq_iff
      · exact and_congr (by simp [aux_sym_3600, aux_sym_3773, aux_sym_204]) aux_sym_8238.aux_injective_lem_363.eq_iff
      · refine (and_congr_right fun hi => ?_).trans (and_congr_left' (by simp [aux_sym_3600, aux_sym_3773, aux_sym_204]))
        obtain rfl : i = i' := Sum.inl.inj (Sum.inl.inj hi)
        rfl
    · refine ⟨fun hp => ?_, fun hp => by cases hp⟩
      rcases p with (_ | _) | a <;> cases congrArg Prod.fst hp
    · refine ⟨fun hp => ?_, fun hp => by cases hp⟩
      rcases p with (_ | _) | a <;> cases congrArg Prod.fst hp
    · refine Iff.trans ?_ Sum.inr_injective.eq_iff.symm
      rcases p with (_ | _) | a <;> simp [aux_sym_4967, aux_sym_3600, aux_sym_3773, aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55]
  · rintro (_ | _) <;> rfl

theorem tendsto_nhds_lem_63 (K K' : ℝ) :
    Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ) * (2 / 2 ^ p.2) + K * (aux_sym_197 p.2 * (p.2 + 1)) + K' / p.1) aux_sym_7389 (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ => (2 / 2 ^ j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h2 : Tendsto (fun j : ℕ => aux_sym_197 j * (j + 1)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ 2 / 2 ^ (j + 1) * 4) atTop (𝓝 (0 * 4)) :=
      ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).comp (tendsto_add_atTop_nat 1)).mul_const 4
    have h4 := h3.sqrt
    rw [zero_mul, Real.sqrt_zero] at h4
    refine h4.congr fun j => ?_
    rw [aux_sym_197, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ j + 1), ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  refine Metric.tendsto_nhds.2 fun ε hε => eventually_curry_iff.2 ?_
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_const_div_atTop_nhds_zero_nat K') (ε / 2) (half_pos hε)] with L hL
  have h5 := (h1.const_mul (L : ℝ)).add (h2.const_mul K)
  rw [mul_zero, mul_zero, add_zero] at h5
  refine ((Metric.tendsto_nhds.1 h5 (ε / 2) (half_pos hε)).mono fun j hj => ?_).filter_mono
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  rw [dist_zero_right] at hL hj ⊢
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem eventually_le_lem_15 (j₀ : ℕ) : ∀ᶠ p in aux_sym_7389, 0 < p.1 ∧ j₀ ≤ p.2 := by
  refine eventually_curry_iff.2 ((eventually_gt_atTop 0).mono fun L hL => ?_)
  exact ((eventually_ge_atTop j₀).mono fun j hj => ⟨hL, hj⟩).filter_mono
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)

end aux_sym_4249.AuxNs65.AuxNs1256
