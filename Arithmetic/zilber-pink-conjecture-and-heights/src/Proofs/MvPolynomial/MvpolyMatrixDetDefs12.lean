import Proofs.Matrix.MatrixSubmoduleFinsetEq7
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : AuxStruct24 l} {A : Subring R} {Ψ h_step_17131 S : Set (Fin l → ℤ)} {g t : aux_sym_5046 n R}

variable (H R) in
structure aux_sym_8465 : Prop extends AuxStruct77 H R where
  aux_sym_8325 : Std H
  aux_sym_3150 : ∀ {i j m ν}, AuxNs1361 H i j m ν → IsUnit (m : R)
  sep : ∃ μ, ∀ a b, H.wt a ≠ H.wt b → IsUnit ((H.wt a ⬝ᵥ μ - H.wt b ⬝ᵥ μ : ℤ) : R)
theorem gen {ι : Type} [Fintype ι] (v : ι → Fin l → ℤ) (h : ∀ i, v i ≠ 0) : ∃ μ, ∀ i, v i ⬝ᵥ μ ≠ 0 := by
  by_contra! e
  have ev : ∀ i μ, MvPolynomial.eval μ (∑ k, MvPolynomial.C (v i k) * MvPolynomial.X k) = v i ⬝ᵥ μ := by simp [dotProduct]
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 (MvPolynomial.funext
    (p := ∏ i, ∑ k, MvPolynomial.C (v i k) * MvPolynomial.X k) (q := 0) fun μ => by
      obtain ⟨i, hi⟩ := e μ
      rw [map_prod, map_zero]; exact Finset.prod_eq_zero (Finset.mem_univ i) ((ev i μ).trans hi))
  exact h i (dotProduct_self_eq_zero.1 (by rw [← ev, hi, map_zero]))
theorem AuxNs1361.aux_sym_5494 (c : AuxNs1361 H i j m ν) : m = (H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i := by
  have := congrFun₂ c.aux_sym_1028 i i
  simp only [Matrix.smul_apply, diagonal_apply_eq, c.two, smul_eq_mul] at this
  omega
theorem Std.aux_sym_5889 (σ : Std H) : ∃ c, 0 < c ∧ (∀ {i j m ν}, AuxNs1361 H i j m ν → m.natAbs ≤ c) ∧
    ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → aux_sym_8465 H R := by
  obtain ⟨μ, hμ⟩ := gen (fun p : {p : Fin n × Fin n // H.wt p.1 ≠ H.wt p.2} => H.wt p.1.1 - H.wt p.1.2) fun p => sub_ne_zero.2 p.2
  obtain ⟨c, hc⟩ := Finite.exists_le fun p : Fin n × Fin n =>
    ((H.L.c p.1 * H.L.c p.2 - H.L.c p.2 * H.L.c p.1) p.1 p.1).natAbs + (H.wt p.1 ⬝ᵥ μ - H.wt p.2 ⬝ᵥ μ).natAbs
  have h1 : ∀ {i j m ν}, AuxNs1361 H i j m ν → m.natAbs ≤ c := fun {i j _ _} d => by
    rw [d.aux_sym_5494]; exact le_of_add_le_left (hc (i, j))
  exact ⟨(aux_sym_6671.aux_sym_9261 H.L ℤ).det.natAbs + 3 + c, by omega, fun d => (h1 d).trans le_add_self, fun c' e R _ u =>
    ⟨σ.aux_sym_1573 (le_of_add_le_left e) u, σ, fun d => aux_sym_9398 u d.ne ((h1 d).trans (le_of_add_le_right e)), μ, fun a b f =>
      aux_sym_9398 u (by rw [← sub_dotProduct]; exact hμ ⟨(a, b), f⟩) ((le_of_add_le_right (hc (a, b))).trans (le_of_add_le_right e))⟩⟩
theorem aux_sym_8465.map (γ : aux_sym_8465 H R) {R' : Type} [CommRing R'] (φ : R →+* R') : aux_sym_8465 H R' :=
  ⟨⟨map_ofNat φ 2 ▸ γ.two.map φ, map_ofNat φ 3 ▸ γ.three.map φ, by
    rw [det_eq_lem_81, ← map_intCast φ, ← det_eq_lem_81]; exact γ.aux_sym_9261.map φ, fun i hi => by
      have := congrArg (Int.castRingHom R').mapMatrix (γ.aux_sym_8325.aux_sym_8728 i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from aux_sym_7816 i] at this
      rw [aux_sym_7816]; exact this⟩, γ.aux_sym_8325, fun d => map_intCast φ _ ▸ (γ.aux_sym_3150 d).map φ,
    γ.sep.imp fun _ h a b e => map_intCast φ _ ▸ (h a b e).map φ⟩
theorem Std.aux_lem_22895 (σ : Std H) (hi : H.wt i ≠ 0) : ∃ j m ν, AuxNs1361 H i j m ν := ⟨_, σ.aux_sym_3150 hi (σ.aux_sym_2786 i).choose_spec.1⟩

theorem aux_mem_lem_1901 (hi : H.wt i ≠ 0) (h : H.wt i ∈ Ψ) {a : R} (ha : a ∈ A) : x H i a ∈ U H A Ψ :=
  Submonoid.subset_closure ⟨i, hi, h, a, ha, rfl⟩
theorem aux_mem_lem_1549 (ν) {u : Rˣ} (h : u.1 ∈ A) (h' : u⁻¹.1 ∈ A) : H.aux_sym_9569 ν u ∈ T H A := Submonoid.subset_closure ⟨ν, u, h, h', rfl⟩
theorem aux_sym_2393 {M : Submonoid (aux_sym_5046 n R)} (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, x H i a ∈ M) : U H A Ψ ≤ M :=
  Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact h i a b c d)
theorem aux_sym_10381 {M : Submonoid (aux_sym_5046 n R)} (h : ∀ ν (u : Rˣ), u.1 ∈ A → u⁻¹.1 ∈ A → H.aux_sym_9569 ν u ∈ M) : T H A ≤ M :=
  Submonoid.closure_le.2 (by rintro _ ⟨ν, u, a, b, rfl⟩; exact h ν u a b)
theorem aux_lem_11908 (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ h_step_17131) : U H A Ψ ≤ U H A h_step_17131 := aux_sym_2393 fun i a b _ c => aux_mem_lem_1901 a (h i a b) c
theorem aux_lem_7219 : T H A ≤ G H Λ A := le_sup_left
theorem aux_le_lem_6528 : U H A Λ ≤ G H Λ A := le_sup_right
theorem aux_lem_27901 : aux_sym_10408 H Λ A ν ≤ G H Λ A := (aux_lem_11908 fun _ _ a => a.1).trans aux_le_lem_6528
theorem aux_mem_lem_2281 (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) {a : R} (ha : a ∈ A) : x H i a ∈ G H Λ A := aux_le_lem_6528 (aux_mem_lem_1901 hi h ha)
theorem aux_lem_12449 {Λ' : AuxStruct24 l} (h : Λ ≤ Λ') : G H Λ A ≤ G H Λ' A := sup_le_sup_left (aux_lem_11908 fun _ _ a => h a) _
theorem aux_lem_28196 {p : aux_sym_5046 n R → Prop} (h1 : p 1) (ht : ∀ t ∈ T H A, ∀ g ∈ G H Λ A, p g → p (t * g))
    (hx : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∀ a ∈ A, ∀ g ∈ G H Λ A, p g → p (x H i a * g)) (hg : g ∈ G H Λ A) : p g := by
  have e : G H Λ A = Submonoid.closure (_ ∪ _) := (Submonoid.closure_union _ _).symm
  rw [e] at hg
  induction hg using Submonoid.closure_induction_left with
  | one => exact h1
  | mul_left y hy g hg ih =>
    rcases hy with hy | ⟨i, a, b, c, d, rfl⟩
    exacts [ht y (Submonoid.subset_closure hy) g (e.ge hg) ih, hx i a b c d g (e.ge hg) ih]
def AuxNs5709 {X : Type} [Monoid X] (M : Submonoid X) : Submonoid X where
  carrier := {g | ∃ g' ∈ M, g * g' = 1 ∧ g' * g = 1}
  one_mem' := ⟨1, one_mem _, one_mul _, one_mul _⟩
  mul_mem' := fun {a b} ⟨a', a1, a2, a3⟩ ⟨b', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ => ⟨b' * a', mul_mem aux_sym_8407 a1,
    by rw [mul_assoc, ← mul_assoc b, aux_sym_6691, one_mul, a2], by rw [mul_assoc, ← mul_assoc a', a3, one_mul, aux_sym_5404]⟩
theorem aux_lem_10361 : T H A ≤ AuxNs5709 (T H A) := aux_sym_10381 fun ν u a b => ⟨_, aux_mem_lem_1549 ν (u := u⁻¹) b a, by simp [aux_sym_611, aux_lem_29525]⟩
theorem AuxStruct77.aux_lem_11867 (γ : AuxStruct77 H R) : U H A Ψ ≤ AuxNs5709 (U H A Ψ) := aux_sym_2393 fun i a b c d =>
  ⟨_, aux_mem_lem_1901 a b (neg_mem d), by simp [γ.aux_sym_9418 a, aux_eq_lem_213]⟩
theorem AuxStruct77.aux_lem_3476 (γ : AuxStruct77 H R) : G H Λ A ≤ AuxNs5709 (G H Λ A) :=
  sup_le (fun _ h => (aux_lem_10361 h).imp fun _ a => ⟨aux_lem_7219 a.1, a.2⟩) fun _ h => (γ.aux_lem_11867 h).imp fun _ a => ⟨aux_le_lem_6528 a.1, a.2⟩
theorem aux_mem_lem_911 (h : 0 ∈ S) (d : Fin n → R) : diagonal d ∈ AuxStruct242 H R S := fun _ _ a => diagonal_apply_ne _ fun e => a (by simpa [e])
theorem aux_mem_lem_681 (h : H.wt i ∈ S) (h' : H.wt i + H.wt i ∈ S) (a : R) : x H i a - 1 ∈ AuxStruct242 H R S := by
  rw [x, add_assoc, add_sub_cancel_left, pow_two (ad H.L R (Pi.single i 1))]
  exact add_mem (Submodule.smul_mem _ _ (aux_mem_lem_2560 h)) (Submodule.smul_mem _ _
    (aux_mem_lem_1909 (aux_mem_lem_2560 (S := {H.wt i}) rfl) (aux_mem_lem_2560 (S := {H.wt i}) rfl) (by rintro _ rfl _ rfl; exact h')))
theorem aux_mem_lem_1032 (h0 : 0 ∈ S) (h : g - 1 ∈ AuxStruct242 H R S) : g ∈ AuxStruct242 H R S := sub_add_cancel g 1 ▸ add_mem h (aux_mem_lem_911 h0 _)
variable (H R) in
def aux_sym_7103 (C : AddSubmonoid (Fin l → ℤ)) : Submonoid (aux_sym_5046 n R) where
  carrier := {g | aux_sym_10576 H.L g ∧ g ∈ AuxStruct242 H R C}
  one_mem' := ⟨aux_lem_25729, aux_mem_lem_911 (zero_mem C) _⟩
  mul_mem' := fun a b => ⟨a.1.mul b.1, aux_mem_lem_1909 a.2 b.2 fun _ c _ d => add_mem c d⟩
theorem aux_sym_5015 (C) : T H A ≤ aux_sym_7103 H R C := aux_sym_10381 fun ν u _ _ => ⟨aux_lem_29195 ν u, aux_mem_lem_911 (zero_mem C) _⟩
theorem AuxStruct77.aux_le_lem_4187 (γ : AuxStruct77 H R) {C : AddSubmonoid (Fin l → ℤ)} (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ C) : U H A Ψ ≤ aux_sym_7103 H R C :=
  aux_sym_2393 fun i a b c _ => ⟨γ.aux_lem_11690 a c, aux_mem_lem_1032 (zero_mem C) (aux_mem_lem_681 (h i a b) (add_mem (h i a b) (h i a b)) c)⟩
theorem AuxStruct77.aux_le_lem_5300 (γ : AuxStruct77 H R) : G H Λ A ≤ aux_sym_7103 H R Λ.toAddSubmonoid := sup_le (aux_sym_5015 _) (γ.aux_le_lem_4187 fun _ _ a => a)
theorem AuxStruct77.aux_lem_22736 (γ : AuxStruct77 H R) (h : g ∈ G H Λ A) : Lie.AuxNs120 H.L g :=
  let ⟨g', _, a, b⟩ := γ.aux_lem_3476 h; ⟨⟨⟨g, g', a, b⟩, rfl⟩, (γ.aux_le_lem_5300 h).1⟩
theorem aux_mem_lem_2079 (h2 : IsUnit (2 : A)) (h : g ∈ G H Λ A) (a b) : g a b ∈ A := by
  obtain ⟨g, -, rfl⟩ := (aux_eq_lem_7060 A h2 Λ).ge h; exact (g a b).2
theorem aux_eq_lem_7364 (h : aux_sym_10576 H.L g) (e : ∀ a, a ≠ j → g a i = 0) (a : R) : g * x H i a = x H j (g j i * a) * g := aux_eq_lem_5041 (by
  rw [h, ← smul_mul_assoc, ← aux_sym_8511]
  congr 2
  ext b
  by_cases f : b = j <;> simp [f, e]) a
theorem aux_eq_lem_6182 (h : t ∈ T H A) : ∃ d, t = diagonal d :=
  (aux_sym_10381 (M := MonoidHom.mrange (diagonalRingHom (Fin n) R)) (fun _ _ _ _ => ⟨_, rfl⟩) h).imp fun _ a => a.symm
theorem aux_eq_lem_1260 (h : t ∈ T H A) (i) (a : R) : t * x H i a = x H i (t i i * a) * t :=
  aux_eq_lem_7364 (aux_sym_5015 ⊤ h).1 (fun b e => by obtain ⟨d, rfl⟩ := aux_eq_lem_6182 h; exact diagonal_apply_ne _ e) a
theorem AuxStruct77.aux_sym_2245 (γ : AuxStruct77 H R) : g ∈ aux_sym_10408 H Λ ⊤ ν ↔ aux_sym_10576 H.L g ∧ g - 1 ∈ AuxStruct242 H R (aux_sym_326 Λ ν 0) :=
  have := γ.aux_eq_lem_9305 (S := Λ) (ν := ν) fun _ a _ b => add_mem a b
  ⟨fun h => this.ge h, fun h => this.le h⟩

theorem aux_sym_8465.aux_lem_290 (γ : aux_sym_8465 H R) (hi : H.wt i ≠ 0) (hj : H.wt j ≠ 0) (e : H.wt i + H.wt j ≠ 0) (a b : R) :
    ∃ y ∈ U H ⊤ {v | ∃ p q : ℕ, v = (p + 1) • H.wt i + (q + 1) • H.wt j}, x H i a * x H j b = x H j b * x H i a * y := by
  obtain ⟨ν, h1, h2⟩ := γ.aux_sym_8325.aux_sym_8482 hi hj e
  let S : ℕ → ℕ → Set (Fin l → ℤ) := fun s t => {v | ∃ p q : ℕ, v = (p + s) • H.wt i + (q + t) • H.wt j}
  have k : ∀ s t s' t', ∀ v ∈ S s t, ∀ w ∈ S s' t', v + w ∈ S (s + s') (t + t') := by
    rintro s t s' t' _ ⟨p, q, rfl⟩ _ ⟨p', q', rfl⟩; exact ⟨p + p', q + q', by module⟩
  have z : ∀ s t, ∀ v ∈ S s t, v ∈ S 0 0 := by rintro s t _ ⟨p, q, rfl⟩; exact ⟨p + s, q + t, rfl⟩
  have P : ∀ a : R, x H i a - 1 ∈ AuxStruct242 H R (S 1 0) := aux_mem_lem_681 ⟨0, 0, by module⟩ ⟨1, 0, by module⟩
  have Q : ∀ a : R, x H j a - 1 ∈ AuxStruct242 H R (S 0 1) := aux_mem_lem_681 ⟨0, 0, by module⟩ ⟨0, 1, by module⟩
  have o : (0 : Fin l → ℤ) ∈ S 0 0 := ⟨0, 0, by module⟩
  have e1 : x H i (-a) * x H j (-b) * (x H j b * x H i a) = 1 := by
    rw [mul_assoc, ← mul_assoc (x H j _)]; simp [γ.aux_sym_9418 hi, γ.aux_sym_9418 hj, aux_eq_lem_213]
  refine ⟨x H i (-a) * x H j (-b) * (x H i a * x H j b), aux_lem_11908 (fun _ _ a => a.1) ((γ.aux_eq_lem_9305 (S := S 1 1) (ν := ν)
    fun v a w b => k 1 1 0 0 v a w (z _ _ w b)).le ⟨((γ.aux_lem_11690 hi _).mul (γ.aux_lem_11690 hj _)).mul ((γ.aux_lem_11690 hi _).mul (γ.aux_lem_11690 hj _)), ?_⟩),
    by rw [← mul_assoc, mul_eq_one_comm.1 e1, one_mul]⟩
  rw [← e1, ← mul_sub, show x H i a * x H j b - x H j b * x H i a =
    (x H i a - 1) * (x H j b - 1) - (x H j b - 1) * (x H i a - 1) by noncomm_ring]
  refine aux_sym_449 (aux_mem_lem_1909 (aux_mem_lem_1909 (aux_mem_lem_1032 o (aux_sym_449 (P _) (z _ _))) (aux_mem_lem_1032 o (aux_sym_449 (Q _) (z _ _))) (k 0 0 0 0))
    (sub_mem (aux_mem_lem_1909 (P a) (Q b) (k 1 0 0 1)) (aux_mem_lem_1909 (Q b) (P a) (k 0 1 1 0))) (k 0 0 1 1)) fun v h => ⟨h, ?_⟩
  obtain ⟨p, q, rfl⟩ := h
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_zero]
  positivity
theorem aux_sym_8422 (h2 : IsUnit (2 : R)) : H.K A = G H ⊤ A := by
  rw [G, T, U, ← Submonoid.closure_union, AuxNs4060.K]
  refine congrArg _ (Set.ext fun g => or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨i, a, b, c, h, d, rfl⟩
    exact ⟨i, a, trivial, b, c, by rw [x, ← h2.mul_left_cancel (d.trans (Ring.mul_inverse_cancel _ h2).symm)]⟩
  · rintro ⟨i, a, -, b, c, rfl⟩
    exact ⟨i, a, b, c, _, Ring.mul_inverse_cancel _ h2, rfl⟩

theorem AuxNs1677 : auxDef_3761 := fun n l H σ => by
  obtain ⟨c, c0, c1, c2⟩ := σ.aux_sym_5889
  refine ⟨c, c0, fun Λ R _ A ok => ?_⟩
  have γ := c2 c le_rfl _ ok.aux_sym_303
  have γ' := c2 c le_rfl _ ok.unit'
  refine ⟨aux_sym_8422 γ'.two, fun g h => ⟨γ'.aux_lem_22736 h, aux_mem_lem_2079 γ.two h, (γ'.aux_lem_3476 h).imp fun _ a => ⟨a.1, a.2.1⟩⟩, fun i hi =>
    ⟨γ'.aux_sym_9418 hi, (σ.aux_sym_2786 i).imp fun _ a => a.1, fun ν u a => aux_eq_lem_6558 ν u i a, fun j hj => ⟨fun e a ha b hb => ?_, fun e => ?_⟩⟩⟩
  · obtain ⟨y, h1, h2⟩ := γ.aux_lem_290 hi hj e ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨_, (subring_eq_lem_3 A γ.two _).le ⟨y, h1, rfl⟩, ?_⟩
    have := congrArg A.subtype.mapMatrix h2
    simp only [map_mul, aux_sym_1708 _ γ.two] at this
    exact this
  · obtain ⟨m, ν, d⟩ := σ.aux_sym_3150 hi e
    exact ⟨m, ν, Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 d.ne) (c1 d))), d.two,
      d.aux_sym_62 γ'.toAuxStruct77 (γ'.aux_sym_3150 d)⟩

theorem aux_eq_lem_11501 (z : ℤ) (ν) (u : Rˣ) : H.aux_sym_9569 (z • ν) u = H.aux_sym_9569 ν (u ^ z) := by
  simp only [AuxNs4060.aux_sym_9569, dotProduct_smul, smul_eq_mul, _root_.zpow_mul]
theorem aux_lem_31648 (ν) (u : Rˣ) (c : ℕ) : H.aux_sym_9569 ν u ^ c = H.aux_sym_9569 ν (u ^ c) := by
  induction c with
  | zero => simp [aux_lem_29525]
  | succ c ih => rw [pow_succ, ih, aux_sym_611, pow_succ]
theorem aux_sym_8465.aux_mem_lem_789 (γ : aux_sym_8465 H R) (c : AuxNs1361 H i j m ν) (hi : H.wt i ∈ Ψ) (hj : H.wt j ∈ Ψ) (u : Rˣ) : H.aux_sym_9569 ν u ∈ U H ⊤ Ψ := by
  obtain ⟨w, hw⟩ := (γ.aux_sym_3150 c).exists_right_inv
  have := c.aux_sym_62 γ.toAuxStruct77 (γ.aux_sym_3150 c) (w * (2 * u - 2)) 1 u (by rw [← mul_assoc, hw]; ring)
  generalize w * (2 * u - 2) = a at this
  rw [show H.aux_sym_9569 ν u = x H j (-(1 * u⁻¹.1)) * (x H i a * x H j 1) * x H i (-(a * u⁻¹.1)) by
    simp only [this, ← mul_assoc, γ.aux_sym_9418 c.aux_lem_193]; simp [mul_assoc, γ.aux_sym_9418 c.aux_sym_231, aux_eq_lem_213]]
  exact mul_mem (mul_mem (aux_mem_lem_1901 c.aux_lem_193 hj trivial) (mul_mem (aux_mem_lem_1901 c.aux_sym_231 hi trivial) (aux_mem_lem_1901 c.aux_lem_193 hj trivial))) (aux_mem_lem_1901 c.aux_sym_231 hi trivial)
theorem Std.aux_decl_511 (σ : Std H) : ∃ V : Matrix (Fin l) (Fin l) ℤ, V.det ≠ 0 ∧
    ∀ k, ∃ i j m, H.wt i = Pi.single k 1 ∧ AuxNs1361 H i j m (V k) := by
  choose s hs using σ.base.1
  choose j m V c using fun k => σ.aux_lem_22895 (i := s k) (by simp [hs])
  refine ⟨of V, fun e => ?_, fun k => ⟨_, _, _, hs k, c k⟩⟩
  obtain ⟨v, v0, aux_sym_6589⟩ := exists_vecMul_eq_zero_iff.2 e
  refine v0 (funext fun k => mul_left_cancel₀ (c k).aux_sym_233.ne' ?_)
  have : ∑ k', v k' * (2 * ∑ a, H.wt a ⬝ᵥ V k' * H.wt a k) = 2 * ∑ a, H.wt a ⬝ᵥ (v ᵥ* of V) * H.wt a k := by
    simp only [vecMul_eq_sum, dotProduct_sum, dotProduct_smul, Finset.mul_sum, Finset.sum_mul, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by show _ = 2 * (_ * _ ⬝ᵥ V _ * _); ring
  simp only [(c _).form, hs, aux_sym_6589] at this
  simpa [Pi.single_apply, mul_comm] using this
theorem aux_lem_991 : aux_sym_3096 := fun n l H σ => by
  obtain ⟨c, c0, -, c2⟩ := σ.aux_sym_5889
  obtain ⟨V, v0, hV⟩ := σ.aux_decl_511
  have aux_sym_10146 := Nat.le_mul_of_pos_right c (Int.natAbs_pos.2 v0)
  refine ⟨_, c0.trans_le aux_sym_10146, fun _ R _ A ok => ?_⟩
  have γ := c2 _ aux_sym_10146 _ ok.aux_sym_303
  have γ' := c2 _ aux_sym_10146 _ ok.unit'
  refine ⟨fun g hg => aux_lem_28196 (p := fun g => ∃ t ∈ T H A, ∃ e ∈ U H A Set.univ, g = t * e) ⟨1, one_mem _, 1, one_mem _, by simp⟩
    ?_ ?_ ((aux_sym_8422 γ'.two).le hg), fun t ht => ?_⟩
  · rintro t ht _ - ⟨t', a, e, b, rfl⟩
    exact ⟨_, mul_mem ht a, e, b, (mul_assoc _ _ _).symm⟩
  · rintro i hi - a ha _ - ⟨t, b, e, d, rfl⟩
    obtain ⟨t', t1, t2, aux_sym_9222⟩ := aux_lem_10361 b
    refine ⟨t, b, _, mul_mem (aux_mem_lem_1901 (Ψ := Set.univ) hi trivial (mul_mem (aux_mem_lem_2079 γ.two (aux_lem_7219 (Λ := ⊤) t1) i i) ha)) d, ?_⟩
    rw [← one_mul (x H i a), ← t2, mul_assoc t, aux_eq_lem_1260 t1, mul_assoc, mul_assoc, ← mul_assoc t', aux_sym_9222, one_mul]
  obtain ⟨t, h, rfl⟩ := (subring_eq_lem A).ge ht
  refine (subring_eq_lem_3 A γ.two _).le ⟨_, ?_, map_pow _ t _⟩
  clear ht
  induction h using Submonoid.closure_induction with
  | one => rw [one_pow]; exact one_mem _
  | mul a b ha hb h1 h2 =>
    obtain ⟨a, rfl⟩ := aux_eq_lem_6182 ha
    obtain ⟨b, rfl⟩ := aux_eq_lem_6182 hb
    rw [(commute_diagonal a b).mul_pow]; exact mul_mem h1 h2
  | mem t h =>
    obtain ⟨ν, u, -, -, rfl⟩ := h
    obtain ⟨e, he⟩ : V.det ∣ (V.det.natAbs : ℤ) := Int.dvd_natAbs.2 dvd_rfl
    rw [aux_lem_31648, pow_mul, ← zpow_natCast, he, mul_comm, _root_.zpow_mul, ← aux_eq_lem_11501, ← vecMul_one ν, ← vecMul_smul, ← adjugate_mul,
      ← vecMul_vecMul, vecMul_eq_sum]
    generalize (u ^ c) ^ e = z
    refine Finset.sum_induction _ (fun ν => H.aux_sym_9569 ν z ∈ U H ⊤ Set.univ) (fun a b c d => by rw [← aux_lem_19528]; exact mul_mem c d)
      (by simp [AuxNs4060.aux_sym_9569]) fun k _ => ?_
    obtain ⟨i, j, m, -, d⟩ := hV k
    rw [aux_eq_lem_11501]; exact γ.aux_mem_lem_789 (Ψ := Set.univ) d trivial trivial _

end aux_sym_6671.aux_sym_5566
