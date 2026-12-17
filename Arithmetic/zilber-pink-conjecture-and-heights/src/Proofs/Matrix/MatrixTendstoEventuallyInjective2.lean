module

public import Proofs.Finset.LogFinsetCardIff4
public import Proofs.Matrix.MatrixTendstoEventually11

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1256
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset auxDef_9505} {j : ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem aux_lem_12168 (s : aux_sym_10109 auxDef_9505 ρ κ) (I : Finset auxDef_9505) (E : Finset ℝ) (j : ℕ) :
    Function.Injective fun u : ρ × κ × aux_sym_8238 I j => aux_sym_3773 s I E j u.1 u.2.1 u.2.2 := by
  rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  have h1 := congrFun h (.inl false)
  have h2 := congrFun h (.inl true)
  simp [aux_sym_3773] at h1 h2
  rw [h1.1, h2.1, aux_sym_8238.aux_injective_lem_363 h1.2]

def aux_sym_3600 (s : aux_sym_10109 auxDef_9505 ρ κ) (I : Finset auxDef_9505) (E : Finset ℝ) (j : ℕ) : AuxNs160 (finsetDef_450 E) where
  U := ρ × κ × aux_sym_8238 I j
  X := finsetDef_84 ρ κ I j
  c u := s.v u.1 u.2.1
  l u := aux_sym_3773 s I E j u.1 u.2.1 u.2.2
  inj := aux_lem_12168 s I E j

theorem aux_lem_32575 (φ : AuxNs2581 (finsetDef_450 E)) (s : aux_sym_10109 auxDef_9505 ρ κ) :
    (aux_sym_3600 s I E j).val φ (.inl false) (aux_sym_2735 s I E j (.inl false)) =
      φ.auxDef_2674 (aux_sym_2084 s I E j) (aux_sym_2735 s I E j) := by
  unfold AuxNs160.val
  congr 1
  · funext z
    simp only [AuxNs160.aux_sym_4751, aux_sym_3600, aux_sym_2084]
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun r _ =>
      (Fintype.sum_prod_type _).trans (sum_congr rfl fun i _ => sum_congr rfl fun ω _ =>
        by dsimp only; congr 1))
  · funext v a
    rcases v with (_ | _) | e <;> simp [aux_sym_2735]

def aux_sym_4967 (φ : AuxNs2581 (finsetDef_450 E)) (v : Matrix ρ κ ℤ) (s' : aux_sym_10109 auxDef_9505 ρ' κ') (I : Finset auxDef_9505) (j : ℕ)
    (h : (∃ r i, v r i ≠ 0) ∨ ∃ u, (aux_sym_3600 s' I E j).c u ≠ 0) : aux_sym_190 ρ κ E :=
  ⟨φ, v, aux_sym_3600 s' I E j, aux_sym_2735 s' I E j (.inl false), h⟩

theorem aux_lem_27698 (φ : AuxNs2581 (finsetDef_450 E)) (s : aux_sym_10109 auxDef_9505 ρ κ) (s' : aux_sym_10109 auxDef_9505 ρ' κ') (hj : #I ≤ j)
    (h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (aux_sym_3600 s' I E j).c u ≠ 0) :
    φ.auxDef_2674 (aux_sym_2084 (s.aux_sym_39 s') I E j) (aux_sym_2735 (s.aux_sym_39 s') I E j) =
      (aux_sym_4967 φ s.v s' I j h).auxDef_140 (finsetDef_299 s.x I E j) fun i => s.β i - integralFinsetDef_2 (s.x i) I j := by
  obtain ⟨h_step_36316⟩ := aux_sym_8238.aux_nonempty_lem hj
  rw [← aux_lem_32575, aux_sym_190.auxDef_140]
  refine (AuxNs160.aux_eq_lem_5199 φ (.inl false) (N := aux_sym_3600 (s.aux_sym_39 s') I E j)
    (N' := (aux_sym_4967 φ s.v s' I j h).aux_sym_10171 (finsetDef_299 s.x I E j))
    (fun | .inl u => (.inl u.1, .inl u.2.1, u.2.2) | .inr u => (.inr u.1, .inr u.2.1, u.2.2))
    ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨.inl (r, i, ω), rfl⟩ hu
    iterate 2 simp [aux_sym_3600, aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55]
    · exact absurd ⟨.inr (r, i, ω), rfl⟩ hu
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) <;> simp [aux_sym_3600, aux_sym_190.aux_sym_10171, aux_sym_4967, aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55]
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) (⟨r', i', ω'⟩ | ⟨r', i', ω'⟩) v
    · simp only [aux_sym_190.aux_sym_10171]
      rw [aux_sym_190.aux_iff_lem_644]
      rcases v with (_ | _) | a
      iterate 2
        change _ ↔ _ ∧ ω = ω'
        simp [aux_sym_3600, aux_sym_3773, aux_sym_204, aux_sym_8238.aux_injective_lem_363.eq_iff]
      · simp only [aux_sym_3600, aux_sym_3773, aux_sym_204, aux_sym_289, finsetDef_299, aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, Sum.elim_inl,
          Prod.mk.injEq, Sum.inl.injEq]
        refine and_congr_right fun h => ?_
        subst h
        exact Setoid.ker_def.symm
    all_goals rcases v with (_ | _) | a <;>
      simp [aux_sym_3600, aux_sym_190.aux_sym_10171, aux_sym_190.aux_sym_2772, aux_sym_4967, aux_sym_3773, aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55]
  · exact h.elim (fun ⟨r, i, hr⟩ => ⟨.inl (r, i, h_step_36316), by simpa [aux_sym_190.aux_sym_10171, aux_sym_4967] using hr⟩)
      fun ⟨u, hu⟩ => ⟨.inr u, hu⟩
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) <;>
      simp [aux_sym_190.aux_sym_10171, aux_sym_190.wt, aux_sym_190.aux_sym_2772, aux_sym_204, aux_sym_3600, aux_sym_3773, aux_sym_2735, aux_sym_4967, aux_sym_10109.aux_sym_39,
        aux_sym_10109.aux_sym_55]

theorem tendsto_nhds_lem_63 (K K' : ℝ) :
    Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ) * (2 / 2 ^ p.2) + K * (aux_sym_197 p.2 * (p.2 + 1)) + K' / p.1)
      aux_sym_7389 (𝓝 0) := by
  have h2 : Tendsto (fun j : ℕ => (2 : ℝ) / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hw : Tendsto (fun j : ℕ => aux_sym_197 j * (j + 1)) atTop (𝓝 0) := by
    have h := (((tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)).const_mul 4).sqrt
    rw [mul_zero, Real.sqrt_zero] at h
    refine h.congr fun j => ?_
    rw [Function.comp_apply, aux_sym_197, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ j + 1),
      ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  have hL := ((tendsto_const_div_atTop_nhds_zero_nat K').comp tendsto_fst).mono_left
    (curry_le_prod (m := (hyperfilter ℕ : Filter ℕ)))
  have hj := Tendsto.curry (la := atTop) (lb := (hyperfilter ℕ : Filter ℕ)) (lc := 𝓝 0)
    (f := fun L j : ℕ => (L : ℝ) * (2 / 2 ^ j) + K * (aux_sym_197 j * (j + 1))) (.of_forall fun L => by
      simpa using ((h2.const_mul (L : ℝ)).add (hw.const_mul K)).mono_left Nat.hyperfilter_le_atTop)
  rw [← add_zero (0 : ℝ)]
  exact hj.add hL

theorem eventually_le_lem_15 (j₀ : ℕ) : ∀ᶠ p in aux_sym_7389, 0 < p.1 ∧ j₀ ≤ p.2 := by
  unfold aux_sym_7389
  exact eventually_curry_iff.2 ((eventually_gt_atTop 0).mono fun L hL =>
    ((eventually_ge_atTop j₀).filter_mono Nat.hyperfilter_le_atTop).mono fun j hj => ⟨hL, hj⟩)

end aux_sym_4249.AuxNs65.AuxNs1256
