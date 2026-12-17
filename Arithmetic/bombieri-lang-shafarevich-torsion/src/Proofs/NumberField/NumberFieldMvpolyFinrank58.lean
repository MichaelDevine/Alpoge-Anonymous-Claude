import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.NumberField.NumberFieldMvpolyFinrank43

noncomputable section

open MvPolynomial NumberField Module aux_sym_4033 aux_sym_4033.aux_sym_7037

namespace aux_sym_7646.E.aux_sym_515

variable {s N n d a b : ℕ} {K : Type} [Field K] [NumberField K] {F : aux_sym_6570 s N K}

theorem aux_lem_9216 {c c' : ℕ} {H H' : ℝ} (l : c ≤ c') (l' : H ≤ H') : numberFieldFinrankAlgHomDef_6 c H F → numberFieldFinrankAlgHomDef_6 c' H' F :=
  fun ⟨L, aux_sym_7635, aux_sym_4725, aux_sym_5959, g, h1, h2⟩ => ⟨L, aux_sym_7635, aux_sym_4725, aux_sym_5959, g, h1.trans l, fun α => aux_lem_29064 l' (h2 α)⟩

omit [NumberField K] in
theorem aux_sym_10990 [CharZero K] (o : AuxStruct3) (aux_sym_7356 : ringHomDef_137) (gi : complexDef_376) (g : AuxNs2921 n d a b F) (φ : K →+* ℂ) {T e' : ℕ} (y : Fin T → K) (h : matrixCoeffEvalDef (aux_sym_6188 y) (N - (n + 1)) e' F) :
    ∃ G : Fin (s + 1) → aux_sym_123 N ℂ, aux_sym_3187 G = map φ F ∧ (∀ j, (G j).totalDegree ≤ d) ∧ (∀ k, aux_sym_49 n d a b k G) ∧ matrixCoeffEvalDef (aux_sym_6188 (φ ∘ y)) (N - (n + 1)) e' (aux_sym_3187 G) := by
  have g' := ((o.fld_484 s N n d a b K F).2 ℂ φ).2 g
  obtain ⟨G, h_step_37178, hG⟩ := o.fld_2015 s N n d a b ℂ _ g'
  have hom : ∀ j, (G j).IsHomogeneous d := fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2
  refine ⟨G, h_step_37178.symm, fun j => (hom j).totalDegree_le, (gi s N n d a b G hom).1 (h_step_37178 ▸ g'), ?_⟩
  have := (aux_sym_7356 s N _ d e' K ℂ φ F g.aux_sym_3079).1 _ h
  rwa [aux_sym_6188, Set.image_insert_eq, map_zero, ← Set.range_comp, h_step_37178] at this

theorem aux_sym_843 (o : AuxStruct3) (e : AuxStruct338) (aux_sym_7356 : ringHomDef_137) : complexDef_376 → auxDef_1232 → finrankRingHomComplexDef → numberFieldFinrankLogDef_19 → AuxNs3287 complexDef_76 → finrankDef_17 := by
  rintro gi ⟨c1, h1, H1⟩ ⟨cm, hm, aux_sym_10576⟩ ⟨E, pE, aux_sym_10146, h3, aux_sym_5587⟩ fd
  obtain ⟨c2, h2, H2⟩ := fd (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.fld_1204 _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((e.fld_1204 _ _).2 a b).2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have aux_sym_1945 : Computable fun σ => σ + c2 (σ + c1 σ + c1 σ) := ad i0 (h2.comp (ad (ad i0 h1) h1))
  have aux_sym_3954 : Computable fun u => cm u * (1 + 1) + ((aux_sym_10146 u + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) + 1 :=
    ad (ad (mu hm (cs _)) (ad (ad (mu (ad h3 (cs 1)) (cs _)) (ad (ad ((e.fld_1204 _ _).2 i0 i0).2.2.2 (cs 0)) (cs 1))) (cs 1))) (cs 1)
  refine ⟨_, aux_sym_3954.comp aux_sym_1945, fun σ s N n d a b K _ _ F sz a0 g aux_sym_3389 M M0 aux_sym_1573 => ?_⟩
  obtain ⟨H, H0, hH⟩ := aux_sym_7269 o.fld_2969 F
  obtain ⟨e', le, y, gc, hy⟩ := H1 σ s N n d a b K F sz a0 g M H M0 H0 hH aux_sym_1573
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨G, h_step_37178, aux_sym_3888, ap, gc'⟩ := aux_sym_10990 o aux_sym_7356 gi g φ y gc
  obtain ⟨k, aux_sym_878, P⟩ := H2 (σ + c1 σ + c1 σ) ⟨s, N, n, d, a, b, e', c1 σ, G, φ ∘ y, 0⟩ ⟨by dsimp only; omega, fun j => (aux_sym_3888 j).trans (by omega)⟩
  obtain ⟨p, aux_sym_8905, τ', aux_sym_3081, mv⟩ := P ⟨a0, aux_sym_3389⟩ (fun k _ => ap k) gc'
  obtain ⟨τ, rfl, h_step_53132⟩ := ((e.transfer _ K ℂ φ (E k) k p y).2 τ').1 aux_sym_3081
  obtain ⟨u, hu⟩ : ∃ u, u = σ + c2 (σ + c1 σ + c1 σ) := ⟨_, rfl⟩
  have ht := aux_sym_5587 u k p _ _ K y τ (by omega) aux_sym_8905 (Nat.mul_pos M0 d.factorial_pos) h_step_53132 fun O h i => (hy i).2 O h
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have aux_sym_8729 : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) D1
  simp only [← hu]
  exact aux_lem_9216 (Nat.mul_le_mul_right _ (by omega)) ((e.aux_sym_9467 (cm u) _ _ _ 1 _ 1 r1 aux_sym_8729).2.2.2.2.2.2.1 (one_mul _).ge).1
    (aux_sym_10576 u s N n d a b K F (by omega) a0 g k _ p φ y τ _ (by omega) (by omega) (aux_sym_8729.trans (e.aux_sym_9467 _ 0 _ 0 0 _ 1 r1 aux_sym_8729).1) (h_step_37178 ▸ mv) fun i =>
      aux_lem_29064 ((Real.exp_le_exp.2 (ht i)).trans (up e.aux_sym_9467 (aux_sym_10146 u) r1 M0 D1 (u := u) (by omega))) (o.fld_2969 K _).1)

theorem aux_sym_650 (o : AuxStruct3) (e : AuxStruct338) (aux_sym_7356 : ringHomDef_137) : computableDef_113 → complexDef_376 → auxDef_1232 → finrankRingHomComplexDef → ringHomDef_22 → numberFieldFinrankLogDef_72 → AuxNs3287 complexDef_476 → finrankComputableCoeffDef := by
  rintro aux_sym_1403 gi ⟨c1, h1, H1⟩ ⟨cm, hm, aux_sym_10576⟩ tt ⟨E, pE, aux_sym_10146, h3, aux_sym_5587⟩ fd J aux_sym_5952
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.fld_1204 _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((e.fld_1204 _ _).2 a b).2.1
  have aux_sym_9569 : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ ^ g σ := fun a b => ((e.fld_1204 _ _).2 a b).2.2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have aux_sym_10311 : Computable fun u => u * (3 * (u * (2 * u) ^ u)) := mu i0 (mu (cs 3) (mu i0 (aux_sym_9569 (mu (cs 2) i0) i0)))
  obtain ⟨s2, h_step_50428, e2⟩ : ∃ s2 : ℕ → ℕ, Computable s2 ∧ ∀ u, s2 u = u + u * (3 * (u * (2 * u) ^ u)) * J (cm u + u) * (2 * u) ^ cm u + u * (3 * (u * (2 * u) ^ u)) :=
    ⟨_, ad (ad i0 (mu (mu aux_sym_10311 (aux_sym_5952.comp (ad hm i0))) (aux_sym_9569 (mu (cs 2) i0) hm))) aux_sym_10311, fun _ => rfl⟩
  obtain ⟨c2, h2, H2⟩ := fd (fun s k => E (s2 (s + k))) ((pE.comp h_step_50428).comp Primrec.nat_add.to_comp).to₂
  obtain ⟨W, aux_sym_3954, aux_sym_5687, aux_sym_3329⟩ := aux_sym_1403 (fun u => cm u * (1 + 1) + ((aux_sym_10146 (s2 u) + 1 + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) + 1 + u)
    (ad (ad (ad (mu hm (cs _)) (ad (ad (mu (ad (ad (h3.comp h_step_50428) (cs 1)) (cs 1)) (cs _)) (ad (ad ((e.fld_1204 _ _).2 i0 i0).2.2.2 (cs 0)) (cs 1))) (cs 1))) (cs 1)) i0)
  have aux_sym_10312 : Computable fun σ => σ + c1 σ + c1 σ := ad (ad i0 h1) h1
  refine ⟨fun σ => W (σ + c1 σ + c1 σ + c2 (σ + c1 σ + c1 σ)), aux_sym_3954.comp (ad aux_sym_10312 (h2.comp aux_sym_10312)), fun σ s N n d a b K _ _ F sz a0 g aux_sym_3389 aux_sym_4713 M H M0 H0 aux_sym_1573 hH => ?_⟩
  obtain ⟨e', le, y, gc, hy⟩ := H1 σ s N n d a b K F sz a0 g M H M0 H0 hH aux_sym_1573
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨G, h_step_37178, aux_sym_3888, ap, gc'⟩ := aux_sym_10990 o aux_sym_7356 gi g φ y gc
  obtain ⟨k, aux_sym_878, P⟩ := H2 (σ + c1 σ + c1 σ) ⟨s, N, n, d, a, b, e', c1 σ, G, φ ∘ y, 0⟩ ⟨by dsimp only; omega, fun j => (aux_sym_3888 j).trans (by omega)⟩
  obtain ⟨p, aux_sym_8905, τ', aux_sym_3081, mv⟩ := P ⟨a0, aux_sym_3389⟩ (fun k _ => ap k) gc'
  obtain ⟨τ, rfl, h_step_53132⟩ := (tt _ K ℂ φ _ k p y τ').1 aux_sym_3081
  have lc := (aux_sym_3329 _).trans (aux_sym_5687 (Nat.add_le_add_left aux_sym_878 (σ + c1 σ + c1 σ)))
  obtain ⟨u, hu⟩ : ∃ u, u = σ + c1 σ + c1 σ + k := ⟨_, rfl⟩
  beta_reduce at h_step_53132 lc ⊢
  rw [← hu] at h_step_53132 lc
  generalize W (σ + c1 σ + c1 σ + c2 (σ + c1 σ + c1 σ)) = c at lc ⊢
  have ht := aux_sym_5587 (s2 u) k _ p _ K y τ (by rw [e2]; omega) (Nat.mul_pos M0 d.factorial_pos) h_step_53132 fun O h i => (hy i).2 O h
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have aux_sym_8729 : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) D1
  refine ⟨cm u + u, by omega, by omega, fun H' h_step_21678 hJ' => ?_⟩
  have aux_sym_5652 : finrank ℚ K ≤ u := by omega
  have aux_sym_1945 : c1 σ ≤ u := by omega
  have aux_sym_4960 := fun i => aux_sym_2965 o.fld_2969 (hy i).1
  have U := up e.aux_sym_9467 (aux_sym_10146 (s2 u) + 1) r1 M0 D1 (d := d) (u := u) (by omega)
  have aux_sym_10729 := aux_sym_8729.trans (e.aux_sym_9467 ((aux_sym_10146 (s2 u) + 1 + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) 0 _ 0 0 _ 1 r1 aux_sym_8729).1
  have aux_sym_7296 := ((e.aux_sym_9467 (cm u) ((aux_sym_10146 (s2 u) + 1 + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) _ _ 1 _ 1 r1 aux_sym_8729).2.2.2.2.2.2.1 (one_mul _).ge).1.trans
    ((e.aux_sym_9467 _ c _ _ 0 _ _ r1 aux_sym_8729).2.2.1 (by omega) le_rfl le_rfl)
  refine aux_lem_9216 (Nat.mul_le_mul_right _ (by omega)) ((aux_sym_196 r1 h_step_21678).1.trans_le (mul_le_mul_of_nonneg_right aux_sym_7296 (by positivity)))
    (aux_sym_10576 u s N n d a b K F (by omega) a0 g k _ p φ y τ _ (by omega) (by omega) (one_le_mul_of_one_le_of_one_le aux_sym_10729 (aux_sym_196 (B := 1) r1 h_step_21678).2) (h_step_37178 ▸ mv) fun i =>
      aux_lem_29064 (fin r1 aux_sym_5652 aux_sym_1945 H0 h_step_21678 D1 hJ' aux_sym_4960 U ((ht i).trans_eq (by rw [← e2]))) (o.fld_2969 K _).1)

end aux_sym_7646.E.aux_sym_515
