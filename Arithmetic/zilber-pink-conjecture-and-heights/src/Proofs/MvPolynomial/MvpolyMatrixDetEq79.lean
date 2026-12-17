import Proofs.MvPolynomial.MvpolyMatrixDet197

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_532
open Matrix Finset
variable {n : ℕ} {ψ a e : M n ℚ} {A C : Subalgebra ℚ (M n ℚ)} {U : Fin 2 → Submodule ℚ (M n ℚ)} {Ψ : M n (MvPolynomial (Fin n × Fin n) ℚ)}
theorem ring_hom_alg_hom_eq_lem_8 (R : Type) [Ring R] [Algebra ℚ R] [StarRing R] [Algebra ℝ R] [Module.Finite ℝ R] [Nontrivial R] :
    ∃ (Z : Type) (_ : CommRing Z) (_ : Algebra ℚ Z) (_ : StarRing Z) (_ : Algebra Z R) (_ : IsScalarTower ℚ Z R) (_ : StarModule Z R)
      (_ : Z →+* ℂ), Function.Injective (algebraMap Z R) ∧ ∀ x, (∀ y, Commute y x) → ∃ z, algebraMap Z R z = x := by
  let Z := Subalgebra.center ℝ R
  obtain ⟨𝔪, _⟩ := Ideal.exists_maximal Z
  letI : Algebra Z R := ⟨Z.val.toRingHom, fun z x => (Subalgebra.mem_center_iff.1 z.2 x).symm, fun _ _ => rfl⟩
  letI : StarRing Z := {
    star z := ⟨star z.1, Subalgebra.mem_center_iff.2 fun x => by simpa using congrArg star (Subalgebra.mem_center_iff.1 z.2 (star x)).symm⟩
    star_involutive z := Subtype.ext (star_star _)
    star_mul x y := Subtype.ext (star_mul _ _)
    star_add x y := Subtype.ext (star_add _ _) }
  exact ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨fun z x => (star_mul _ _).trans
    (Subalgebra.mem_center_iff.1 (star z).2 _)⟩, (IsAlgClosed.lift (R := ℝ) (S := Z ⧸ 𝔪) (M := ℂ)).toRingHom.comp (Ideal.Quotient.mk 𝔪),
    Subtype.val_injective, fun x h => ⟨⟨x, Subalgebra.mem_center_iff.2 h⟩, rfl⟩⟩
theorem aux_sym_216 (f : aux_sym_8003 ψ a e A C U Ψ) : ∃ (S S' : Set (M n ℚ)) (c₀ : ℕ), S.Finite ∧ S'.Finite ∧ S ⊆ B a ∧ S' ⊆ A ∧ 0 < c₀ ∧
    ∀ (R : Type) [Ring R] [Algebra ℚ R] [StarRing R] [Algebra ℝ R] [Module.Finite ℝ R] [Nontrivial R] (κ : M n ℚ →ₗ[ℚ] R) q Λ₀ Λ E tr,
    aux_sym_10430 ψ a κ → aux_sym_6599 q Λ₀ Λ E tr → 0 < q → c₀ ∣ q → (∀ x ∈ S, q • κ x ∈ Λ₀ ∧ tr (κ x) ≤ q) → (∀ x ∈ S', q • κ x ∈ Λ) →
    ∀ (N : ℕ) (g u : R), 0 < N → g = 1 + (q ^ 8 * N) • u → u ∈ Λ → star g * g = 1 → g * star g = 1 → g * (1 - κ e) = 1 - κ e →
    (∀ c ∈ C, e * c * e = c → κ c ∈ E ∧ star g * κ c * g ∈ E) → ∃ G, ∃ v ∈ Λ, G = 1 + N • v ∧ star G * G = 1 ∧ G * κ e = g * κ e ∧
      (∀ c ∈ C, Commute (κ c) G) ∧ ∀ j (W : Submodule ℚ R), (∀ z, (∀ y, Commute y z) → ∀ y ∈ U j, (z + star z) * κ y ∈ W) →
        ∀ x ∈ U j, G * κ x * star G ∈ W := by
  have sk := f.fx.sk
  obtain ⟨AB, aux_sym_5273, aux_sym_905, aux_sym_9017⟩ := f.le
  obtain ⟨e1, e2, aux_sym_2158⟩ := f.aux_sym_2758
  obtain ⟨_, b, b', ν, hb, n1, aux_sym_6544⟩ := f.fx.aux_sym_344
  obtain ⟨aux_sym_5653, c, c', hc, -⟩ := aux_sym_10312 f.nd
  let C₀ := C.toSubmodule ⊓ LinearMap.eqLocus (LinearMap.mulLeftRight ℚ (e, e)) .id
  have aux_sym_9486 : ∀ x ∈ C₀, aux_sym_92 ψ x ∈ C₀ := fun x p => ⟨f.aux_sym_9486 x p.1, by
    simpa only [sk.mul, e2, ← mul_assoc] using! congrArg (aux_sym_92 ψ) (show e * x * e = x from p.2)⟩
  obtain ⟨_, d, hd, d0⟩ := trace_ne_zero_of_linear_map_lem (U := C₀) (aux_sym_92 ψ) aux_sym_9486 sk.aux_sym_4684 (fun x y => by rw [← sk.aux_sym_79, sk.mul, sk.aux_sym_4684]) fun x p h => by_contra fun z =>
    (f.pos x p.1 p.2 z).ne' ((trace_mul_comm _ _).trans (h _ (aux_sym_9486 x p)))
  have aux_sym_6643 : ∀ i, 0 < (aux_sym_92 ψ (d i) * d i).trace⁻¹ := fun i => inv_pos.2 (f.pos _ (hd.m i).1 (hd.m i).2 fun z => d0 i (by simp [z]))
  generalize hw : (fun i => (aux_sym_92 ψ (d i) * d i).trace⁻¹) = w
  simp only [congrFun hw] at hd aux_sym_6643
  have h_step_748 : ∀ y, (∀ x ∈ A, Commute x y) → ∀ x ∈ C₀, y * x ∈ C₀ ∧ x * y ∈ C₀ := fun y p x r => by
    have : e * x * e = x := r.2
    exact ⟨⟨C.mul_mem (f.aux_sym_1126 y p).1 r.1, show e * (y * x) * e = y * x by
      rw [← mul_assoc, (f.aux_sym_1126 y p).2, mul_assoc y, mul_assoc y, this]⟩, C.mul_mem r.1 (f.aux_sym_1126 y p).1, show e * (x * y) * e = x * y by
      rw [← mul_assoc, mul_assoc _ y, ← (f.aux_sym_1126 y p).2, ← mul_assoc, this]⟩
  have aux_sym_3450 : ∀ x, ∑ i, d i * x * w i • aux_sym_92 ψ (d i) ∈ A := fun x => mem_of_subalgebra_lem_22 f.nd fun y p => (hd.aux_sym_1126 (h_step_748 y p) x).symm
  have h_step_10505 : ∀ i, d i ∈ B a ∧ w i • aux_sym_92 ψ (d i) ∈ B a := fun i => ⟨aux_sym_5273 (hd.m i).1, aux_sym_5273 (hd.m' i).1⟩
  obtain ⟨c₁, c1, hc1⟩ := aux_sym_713 fun i : (Fin aux_sym_5653 ⊕ Fin aux_sym_5653) × Fin n × Fin n => i.1.elim c c' i.2.1 i.2.2
  choose c₂ c2 aux_sym_514 using fun i : Fin n × Fin n => aux_decl_80 (Ψ i.1 i.2)
  refine ⟨{1, ∑ i, w i • aux_sym_92 ψ (d i) * d i} ∪ (Set.range b ∪ Set.range fun i => b' i * ν), Set.range c ∪ (Set.range c' ∪ Set.range
    fun j => ∑ i, d i * c' j * w i • aux_sym_92 ψ (d i)), 3 * (c₁ * ∏ i, c₂ i), Set.toFinite _, Set.toFinite _, ?_, ?_,
    mul_pos three_pos (mul_pos c1 (prod_pos fun i _ => c2 i)), ?_⟩
  · rintro _ ((rfl | rfl) | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [one_mem _, sum_mem fun i _ => mul_mem (h_step_10505 i).2 (h_step_10505 i).1, hb.m i, (B a).mul_mem (hb.m' i) (aux_sym_6544 a (Commute.refl a))]
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [hc.m i, hc.m' i, aux_sym_3450 _]
  intro R _ _ _ _ _ _ κ q Λ₀ Λ E tr k r q0 aux_sym_3308 hS hS' N g u aux_sym_3759 eg h_step_14901 g1 g2 aux_sym_8244 aux_sym_3303
  obtain ⟨Z, _, _, _, _, _, _, τ, inj, aux_sym_625⟩ := ring_hom_alg_hom_eq_lem_8 R
  obtain ⟨s, π, t, hT⟩ := aux_sym_5344 f.fx hb n1 aux_sym_6544 k inj aux_sym_625
  obtain ⟨q', hq⟩ := (dvd_mul_right _ _).trans aux_sym_3308
  have aux_sym_7269 : ∀ x ∈ _, ∀ j, 2 * tr (κ x) < (q ^ (j + 2) * N : ℕ) := fun x p j => (mul_le_mul_of_nonneg_left (hS x p).2 two_pos.le).trans_lt (by
    have := mul_pos (pow_pos q0 j) aux_sym_3759
    have : 3 ≤ q := by omega
    exact_mod_cast (by rw [pow_add, mul_right_comm, sq]; nlinarith : 2 * q < q ^ (j + 2) * N))
  let O := Λ.comap (algebraMap Z R)
  have cm : ∀ {j}, c j ∈ B a ∧ c' j ∈ B a := ⟨AB (hc.m _), AB (hc.m' _)⟩
  have T1 : ∀ x y, (s (x * y)).trace = (s (y * x)).trace := fun x y => by rw [t.aux_sym_10448, t.aux_sym_10448, trace_mul_comm]
  have aux_sym_1183 : ∀ x ∈ Λ, q ^ 2 • (s x).trace ∈ O := fun x p => by
    obtain ⟨A, A', i, i', h⟩ := r.aux_sym_4629
    refine (h _).2 ?_
    rw [← Algebra.commutes, mul_assoc, i', mul_one, ← one_mul x, ← i, mul_assoc, T1, map_nsmul, hT, smul_sum]
    refine sum_mem fun i _ => ?_
    simpa only [smul_mul_assoc, mul_smul_comm, smul_smul, sq] using
      mul_mem (mul_mem (hS _ (.inr (.inl ⟨i, rfl⟩))).1 ((h x).1 p)) (hS _ (.inr (.inr ⟨i, rfl⟩))).1
  have aux_sym_6445 : ∀ y ∈ _, ∀ x ∈ Λ, q ^ 3 • (s (κ y * x)).trace ∈ O := fun y p x m => by
    simpa only [smul_mul_assoc, map_nsmul, trace_smul, smul_smul, ← pow_succ] using aux_sym_1183 _ (mul_mem (hS' y p) m)
  have aux_sym_3388 : ∀ (z : Fin aux_sym_5653 → Z) j, (∀ i, q ^ j • z i ∈ O) → q ^ (j + 1) • π (∑ i, z i • up Z (c i)) ∈ Λ := fun z j h => by
    simpa only [map_sum, map_smul, t.pu cm.1, smul_sum, map_nsmul, smul_mul_smul_comm, ← pow_succ, ← Algebra.smul_def] using
      Λ.sum_mem (t := univ) fun i _ => mul_mem (show algebraMap Z R _ ∈ Λ from h i) (hS' _ (.inl ⟨i, rfl⟩))
  have h_step_42461 : ∀ (i : Fin aux_sym_5653 ⊕ Fin aux_sym_5653) j l, q • up Z (i.elim c c') j l ∈ O := fun i j l => by
    obtain ⟨_, rfl⟩ := ((dvd_mul_right _ _).mul_left 3).trans aux_sym_3308
    obtain ⟨z, h⟩ := hc1 (i, j, l)
    rw [mul_comm, mul_smul, alg_hom_eq_lem_74, ← map_nsmul, h, map_intCast]
    exact nsmul_mem (intCast_mem O z) _
  have sc : ∀ {y x}, y ∈ B a → Commute (κ y) x → Commute (up Z y) (s x) := fun p h =>
    (t.sl p _).1.symm.trans ((congrArg s h).trans (t.sl p _).2)
  have ex : ∀ x, (∀ y, (∀ x ∈ A, Commute x y) → Commute (κ y) x) → ∑ j, (s (κ (c' j) * x)).trace • up Z (c j) = s x := fun x h => by
    simpa only [t.sl cm.2] using hc.trace_sum_eq_of_subalgebra_lem fun y p => (sc (aux_sym_5273 (f.aux_sym_1126 y p).1) (h y p)).symm
  obtain ⟨P, hP⟩ : ∃ P : R →+ R, ∀ x, ∑ i, κ (w i • aux_sym_92 ψ (d i)) * (x * κ (d i)) = P x := ⟨AddMonoidHom.mk'
    (fun x => ∑ i, κ (w i • aux_sym_92 ψ (d i)) * (x * κ (d i))) fun x y => by
    simp only [mul_add, add_mul, sum_add_distrib], fun _ => rfl⟩
  have aux_sym_918 : ∀ x ∈ Λ, q ^ 4 • P x ∈ Λ := fun x m => by
    rw [← t.aux_sym_6886 (P x), ← ex _ fun y p => ?_]
    · refine aux_sym_3388 _ 3 fun j => ?_
      convert aux_sym_6445 _ (.inr (.inr ⟨j, rfl⟩)) x m using 2
      simp only [← hP, mul_sum, sum_mul, map_sum, trace_sum, k.mul (h_step_10505 _).1 (mul_mem cm.2 (h_step_10505 _).2), k.mul cm.2 (h_step_10505 _).2, mul_assoc,
        T1 (κ (d _))]
    have : ∑ i, κ (y * w i • aux_sym_92 ψ (d i)) * (x * κ (d i)) = ∑ i, κ (w i • aux_sym_92 ψ (d i)) * (x * κ (d i * y)) :=
      hd.symm.aux_sym_8755 (((LinearMap.mul ℚ R).compl₂ (LinearMap.mulLeft ℚ x)).compl₁₂ κ κ) (h_step_748 y p)
    simpa only [Commute, SemiconjBy, ← hP, mul_sum, sum_mul, mul_assoc, k.mul (aux_sym_5273 (f.aux_sym_1126 y p).1) (h_step_10505 _).2,
      k.mul (h_step_10505 _).1 (aux_sym_5273 (f.aux_sym_1126 y p).1)] using this
  have h_step_10493 : g ∈ Λ := eg ▸ add_mem (one_mem _) (nsmul_mem h_step_14901 _)
  have sg : star g = 1 + (q ^ 8 * N) • star u := by rw [eg, star_add, star_one, star_nsmul]
  have aux_sym_2037 : ∀ x ∈ C₀, Commute (κ x) g := fun x p => by
    obtain ⟨-, -, j, hj⟩ := r.st _ (add_mem (mul_mem (aux_sym_918 _ (r.st u h_step_14901).1) h_step_10493) (nsmul_mem (mul_mem (aux_sym_918 1 (one_mem _)) h_step_14901) q))
    have := aux_sym_6963 r.aux_sym_7758 r.pos (w := w) (k := fun i => κ (d i)) (k' := fun i => star g * κ (d i) * g) (N := q ^ 3 * N) (t := -j)
      (fun i => ⟨aux_sym_6643 i, (aux_sym_3303 _ (hd.m i).1 (hd.m i).2).1, (aux_sym_3303 _ (hd.m i).1 (hd.m i).2).2, by
        simp only [star_mul, star_star, mul_assoc, r.aux_sym_6077 (star g), g2, mul_one, ← mul_assoc g, one_mul]⟩) (by
        have p1 := hP 1
        have p2 := congrArg (· * g) (hP (star g))
        simp only [map_smul, k.st (h_step_10505 _).1, one_mul, sum_mul, mul_assoc _ _ g] at p1 p2
        simp only [mul_assoc _ _ g, p1, p2, Int.cast_neg, ← hj, mul_neg, ← nsmul_eq_mul, ← map_nsmul tr, ← map_sub, ← map_neg]
        rw [sg, map_add, add_mul, show P 1 * g = P 1 + (q ^ 8 * N) • (P 1 * u) by
          rw [eg, mul_add, mul_one, mul_smul_comm]]
        simp only [smul_mul_assoc, map_nsmul P]
        congr 1
        module) (by simpa only [map_sum, k.mul (h_step_10505 _).2 (h_step_10505 _).1, map_smul, k.st (h_step_10505 _).1] using aux_sym_7269 _ (.inl (.inr rfl)) 1)
    rw [← hd.e x p, map_sum]
    refine Commute.sum_left _ _ _ fun i _ => map_smul κ _ _ ▸ Commute.smul_left ?_ _
    simpa only [← mul_assoc, g2, one_mul] using! (congrArg (g * ·) (this i)).symm
  have h_step_43083 := mul_pos (pow_pos q0 8) aux_sym_3759
  have aux_sym_10152 : ∀ {x}, Commute x g → Commute x u := fun h => aux_eq_lem_12967 h_step_43083 (by
    simpa only [eg, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using h.eq)
  have aux_sym_2519 : u * κ e = u := (sub_eq_zero.1 (aux_eq_lem_12967 h_step_43083 (by
    rwa [eg, add_mul, one_mul, smul_mul_assoc, add_eq_left, mul_one_sub, ← smul_zero (q ^ 8 * N)] at aux_sym_8244))).symm
  have aux_sym_8751 := ex u fun y p => by
    have h1 := aux_sym_10152 (aux_sym_2037 e ⟨aux_sym_2158, show e * e * e = e by rw [e1, e1]⟩)
    have h2 := (aux_sym_10152 (aux_sym_2037 _ (h_step_748 y p e ⟨aux_sym_2158, show e * e * e = e by rw [e1, e1]⟩).1)).eq
    rwa [k.mul (aux_sym_5273 (f.aux_sym_1126 y p).1) (aux_sym_5273 aux_sym_2158), mul_assoc, h1.eq, aux_sym_2519, ← k.mul (aux_sym_5273 (f.aux_sym_1126 y p).1) (aux_sym_5273 aux_sym_2158), ← (f.aux_sym_1126 y p).2,
      k.mul (aux_sym_5273 aux_sym_2158) (aux_sym_5273 (f.aux_sym_1126 y p).1), ← mul_assoc, aux_sym_2519] at h2
  have aux_sym_2778 : ∀ i j, (q ^ 4 • s u) i j ∈ O := fun i j => by
    simpa only [← aux_sym_8751, Matrix.smul_apply, Matrix.sum_apply, smul_sum, smul_mul_smul_comm, ← pow_succ, smul_eq_mul] using!
      O.sum_mem (t := univ) fun l _ => mul_mem (aux_sym_6445 _ (.inr (.inl ⟨l, rfl⟩)) u h_step_14901) (h_step_42461 (.inl l) i j)
  have y2 : ∀ i j, (q ^ 5 • (s u + aux_sym_2528 (s u))) i j ∈ O := fun i j => by
    have : q • star ((q ^ 4 • s u) i j) ∈ O := by
      simpa only [← algebraMap_star_comm, ← map_nsmul] using! (r.st _ (aux_sym_2778 i j)).1
    simpa only [Matrix.smul_apply, Matrix.add_apply, smul_add, star_nsmul, smul_smul, ← pow_succ'] using!
      add_mem (nsmul_mem (aux_sym_2778 i j) q) this
  have aux_sym_2081 : a ∈ B a := Commute.refl a
  obtain ⟨l, hl⟩ := aux_sym_625 (κ a) (k.aux_sym_625 _ fun y p => (k.mul p aux_sym_2081).symm.trans ((congrArg κ (Commute.symm p)).trans (k.mul aux_sym_2081 p)))
  have a1 : ∀ x, up Z a * s x = l • s x ∧ s x * up Z a = l • s x := fun x => by
    simp only [← (t.sl aux_sym_2081 x).1, ← (t.sl aux_sym_2081 x).2, ← hl, ← Algebra.commutes, ← Algebra.smul_def, map_smul, and_self]
  have a2 : ∀ x, up Z a * aux_sym_2528 (s x) = -l • aux_sym_2528 (s x) := fun x => by
    simpa only [map_mul, aux_eq_lem_6579, aux_eq_lem_3440, show star l = -l from inj (by
      rw [algebraMap_star_comm, map_neg, hl, ← k.st aux_sym_2081, f.fx.as, map_neg])] using congrArg aux_sym_2528 (a1 x).1
  have aux_sym_9003 : ∀ x y, s x * aux_sym_2528 (s y) = 0 := fun x y => by
    refine (((f.fx.aux_sym_4696 a fun _ p => Commute.symm p).2 f.fx.a0).map (up Z)).mul_right_eq_zero.1 (aux_eq_lem_12967 two_pos ?_)
    have := mul_assoc (s x) (up Z a) (aux_sym_2528 (s y))
    rw [(a1 x).2, a2, smul_mul_assoc, mul_smul_comm, neg_smul] at this
    rw [← mul_assoc, (a1 x).1, smul_mul_assoc, two_smul, smul_zero, add_eq_zero_iff_eq_neg, ← this]
  have aux_sym_6212 : ∀ x y, aux_sym_2528 (s x) * s y = 0 := fun x y => by simpa only [map_mul, aux_eq_lem_9094, map_zero] using congrArg aux_sym_2528 (aux_sym_9003 x y)
  have aux_sym_6198 : ∀ x, Commute (up Z a) (s x) := fun x => (a1 x).1.trans (a1 x).2.symm
  obtain ⟨x, hx⟩ : ∃ x, (q ^ 8 * N) • u = x := ⟨_, rfl⟩
  have m1 : (1 + s (star x)) * (1 + s x) = 1 := by
    have : star x + x + star x * x = 0 := by
      rw [eg, hx, star_add, star_one] at g1
      linear_combination (norm := noncomm_ring) g1
    have := congrArg s this
    rw [map_add, map_add, t.aux_sym_10448, map_zero] at this
    linear_combination (norm := noncomm_ring) this
  have d2 : (1 + aux_sym_2528 (s x)).det = star (1 + s x).det := by
    rw [show 1 + aux_sym_2528 (s x) = aux_sym_2528 (1 + s x) by rw [map_add, map_one]]; exact ((starRingEnd Z).map_det _).symm
  have d1 : (1 + s x).det = 1 := by
    obtain ⟨z, m, h⟩ := aux_lem_25567 aux_sym_2778 (q ^ 4 * N)
    rw [smul_smul, mul_right_comm, ← pow_add, ← map_nsmul, hx] at h
    obtain ⟨-, -, j, hj⟩ := r.st _ m
    refine inj ((aux_sym_6963 r.aux_sym_7758 r.pos (w := fun _ : Unit => 1) (k := fun _ => algebraMap Z R 1) (N := q ^ 4 * N) (t := -j) (fun _ =>
      ⟨one_pos, (r.aux_sym_5619 _ fun _ => (Algebra.commutes _ _).symm).1, (r.aux_sym_5619 _ fun _ => (Algebra.commutes _ _).symm).1, by
        simp only [← algebraMap_star_comm, ← map_mul, ← d2]
        rw [← sk.det, map_add, sk.aux_sym_62, ← t.fld_2875, ← det_mul, m1, det_one, star_one, one_mul]⟩) ?_ ?_ ()).symm)
    · simp only [h, univ_unique, sum_singleton, map_one, star_one, one_smul, one_mul, map_add, map_nsmul, hj, Int.cast_neg]
      push_cast; ring
    simpa only [univ_unique, sum_singleton, map_one, star_one, one_smul, one_mul, k.one] using aux_sym_7269 _ (.inl (.inl rfl)) 2
  have aux_sym_7858 : 1 + s x + aux_sym_2528 (s x) = 1 + (q ^ 3 * N) • q ^ 5 • (s u + aux_sym_2528 (s u)) := by
    simp only [← hx, map_nsmul]; module
  have aux_sym_4502 : s x * up Z e = s x := by rw [← (t.sl (aux_sym_5273 aux_sym_2158) x).2, ← hx, smul_mul_assoc, aux_sym_2519]
  obtain ⟨h1, h2, h3, h4⟩ := f.pull (O := O) τ (fun z m => ⟨(isIntegral_algHom_iff (algebraMap Z R).toIntAlgHom inj).1 (r.st _ m).2.1,
    fun h => by_contra fun z0 => by
      obtain ⟨v, aux_sym_6589⟩ := (r.aux_sym_5619 _ fun _ => (Algebra.commutes z _).symm).2 m ((map_ne_zero_iff _ inj).2 z0)
      obtain ⟨z', hz⟩ := aux_sym_625 ↑v⁻¹ fun y => Commute.units_inv_right (aux_sym_6589 ▸ (Algebra.commutes z y).symm)
      simpa [h] using congrArg τ (inj (by rw [map_mul, hz, ← aux_sym_6589, v.mul_inv, map_one]) : z * z' = 1)⟩)
    (y := (q ^ 2 * q' * N) • q ^ 5 • (s u + aux_sym_2528 (s u))) rfl (by rw [aux_sym_7858, smul_smul 3, pow_succ q 2]; congr 2; rw [hq]; ring)
    (fun i j => nsmul_mem (y2 i j) _) (aux_sym_9003 x x) (a1 x).1 (a2 x) d1 (by rw [d2, d1, star_one]) (by
      have aux_sym_1112 := congrArg aux_sym_2528 m1
      simp only [map_mul, map_add, map_one] at aux_sym_1112
      rw [map_add, map_add, sk.aux_sym_62, ← t.fld_2875, show aux_sym_92 ψ (s x) = aux_sym_2528 (s (star x)) by rw [t.fld_2875, aux_eq_lem_14421, aux_eq_lem_9094]]
      linear_combination (norm := noncomm_ring) m1 + aux_sym_1112 + aux_sym_9003 (star x) x + aux_sym_6212 (star x) x) (by
      have := congrArg aux_sym_2528 aux_sym_4502
      rw [map_mul, aux_eq_lem_6579] at this
      linear_combination (norm := noncomm_ring) -aux_sym_4502 - this) fun y p h => by
      have := sc (aux_sym_5273 p) (hx ▸ (aux_sym_10152 (aux_sym_2037 y ⟨p, h⟩)).smul_right _ : Commute (κ y) x)
      exact ((Commute.one_right _).add_right this).add_right (by simpa only [aux_eq_lem_6579] using this.map aux_sym_2528)
  have bG : aux_sym_2528 (aux_sym_9184 Ψ (1 + s x + aux_sym_2528 (s x))) = aux_sym_9184 Ψ (1 + s x + aux_sym_2528 (s x)) := by
    rw [aux_lem_7174, map_add, map_add, map_one, aux_eq_lem_9094, add_right_comm]
  obtain ⟨y, h_step_28263, aux_sym_9215⟩ : ∃ y : M n Z, (∀ i j, y i j ∈ O) ∧ aux_sym_9184 Ψ (1 + s x + aux_sym_2528 (s x)) = 1 + (q ^ 2 * N) • y := by
    choose y h_step_28263 aux_sym_9215 using fun i => (aux_sym_514 i Z O (q ^ 3 * N) (fun j => (1 : M n Z) j.1 j.2) (fun j => (q ^ 5 • (s u + aux_sym_2528 (s u))) j.1 j.2)
      fun j => ⟨O.matrix.one_mem j.1 j.2, y2 _ _⟩).2
    choose v aux_sym_6589 using fun i => (((dvd_prod_of_mem c₂ (mem_univ i)).mul_left c₁).mul_left 3).trans aux_sym_3308
    refine ⟨of fun i j => v (i, j) • y (i, j), fun i j => nsmul_mem (h_step_28263 _) _, ?_⟩
    rw [aux_sym_7858]
    nth_rw 2 [← f.aux_sym_62]
    ext i j
    refine aux_eq_lem_12967 (c2 (i, j)) ((aux_sym_9215 (i, j)).trans ?_)
    rw [Matrix.add_apply, smul_add, Matrix.smul_apply, of_apply, smul_smul, smul_smul, mul_right_comm (c₂ _), ← aux_sym_6589, ← mul_assoc, ← pow_succ']
    rfl
  generalize aux_sym_9184 Ψ (1 + s x + aux_sym_2528 (s x)) = G at h1 h2 h3 h4 bG aux_sym_9215
  have aG := h3 a aux_sym_905
  have p1 : π 1 = 1 := by rw [← map_one (up Z), t.pu (one_mem _), k.one]
  have aux_sym_6872 : star (π G) = π (aux_sym_92 ψ G) := by rw [← t.aux_sym_8149 aG, bG]
  refine ⟨π G, q ^ 2 • π y, ?_, by rw [aux_sym_9215, map_add, p1, map_nsmul, smul_smul, mul_comm], by
    rw [aux_sym_6872, ← t.pm (sk.aux_sym_1126 (by rw [aux_eq_lem_3455, f.fx.as, map_neg]) aG), h2, p1], ?_, fun y p => ?_, fun j W h y p => ?_⟩
  · rw [← hc.trace_sum_eq_of_subalgebra_lem (X := y) fun z p => aux_eq_lem_12967 (mul_pos (pow_pos q0 2) aux_sym_3759) (by
      simpa only [aux_sym_9215, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using (h3 z (f.aux_sym_1126 z p).1).symm.eq)]
    refine aux_sym_3388 _ 1 fun i => ?_
    simpa only [pow_one, trace, diag_apply, mul_apply, smul_sum, smul_mul_assoc] using!
      O.sum_mem (t := univ) fun j _ => O.sum_mem (t := univ) fun l _ => mul_mem (h_step_42461 (.inr i) j l) (h_step_28263 l j)
  · have : π (aux_sym_2528 (s x) * up Z e) = 0 := by rw [← one_mul (π _), ← t.aux_sym_6886 1, ← t.pm (aux_sym_6198 1), ← mul_assoc, aux_sym_9003, zero_mul, map_zero]
    rw [← t.pu (aux_sym_5273 aux_sym_2158), ← t.pm aG, h1, add_mul, map_add, this, add_zero, t.pm ((Commute.one_right _).add_right (aux_sym_6198 x)), map_add, p1,
      t.aux_sym_6886, eg, hx]
  · rw [← t.pu (aux_sym_5273 p), Commute, SemiconjBy, ← t.pm aG, ← t.pm (Commute.map (aux_sym_5273 p) (up Z)), (h3 y p).eq]
  obtain ⟨z, v, aux_sym_6589, aux_sym_3994⟩ := h4 j y p
  have h_step_11545 := congrArg aux_sym_2528 aux_sym_3994
  simp only [map_mul, aux_eq_lem_14421, bG, aux_eq_lem_6579, map_sum, aux_eq_lem_3440] at h_step_11545
  refine (W.smul_mem_iff (two_ne_zero (α := ℚ))).1 ?_
  rw [aux_sym_6872, ← t.pu (aux_sym_9017 j y p), ← t.pm aG, ← t.pm (aG.mul_right (Commute.map (aux_sym_9017 j y p) (up Z))), two_smul, ← map_add,
    congrArg₂ (· + ·) aux_sym_3994 h_step_11545, ← sum_add_distrib, map_sum]
  exact sum_mem fun i _ => by simpa only [← add_smul, map_smul, t.pu (aux_sym_9017 j _ (aux_sym_6589 i)), ← algebraMap_star_comm, ← map_add,
    ← Algebra.smul_def] using h _ (fun _ => (Algebra.commutes (z i) _).symm) _ (aux_sym_6589 i)

end aux_sym_6671.aux_sym_532
