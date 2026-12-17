import Proofs.Padic.PadicMvpolyMatrixEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs2111.M
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.Z.AuxNs34
open MvPolynomial (eval X aeval)
variable {p n : ℕ} [hp : Fact p.Prime] {D : AuxStruct54} {C : D.AuxNs171} {S : aux_sym_10408 p → (aux_sym_5908 → aux_sym_5046 D.n ℤ_[p]) → aux_sym_5046 D.n ℂ} {u : aux_sym_10408 p}
  {ρ ρ' : aux_sym_5908 → aux_sym_5046 D.n ℤ_[p]} {y : aux_sym_3583 D.n ℝ} {θ θ' : aux_sym_3583 D.n ℂ} {b : Finset ℂ}

lemma aux_eq_lem_2783 (a b : aux_sym_5046 n ℤ_[p]) : aux_decl_331 (a * b) = aux_decl_331 a * aux_decl_331 b := Matrix.map_mul (f := PadicInt.Coe.ringHom)
omit hp in
lemma aux_sym_1859 {K ι : Type} [Field K] [Fintype ι] (ν : AbsoluteValue K ℝ) (P : MvPolynomial ι K) (z : ι → K) {η : ℝ} (h : 0 < η) :
    ∃ ε > 0, ∀ z', (∀ i, ν (z' i - z i) < ε) → ν (eval z' P - eval z P) < η := by
  letI := ν.toNormedField
  obtain ⟨ε, e, k⟩ := Metric.continuous_iff.1 P.continuous_eval z η h
  exact ⟨ε, e, fun z' a => (dist_eq_norm _ _).symm.trans_lt (k z' ((dist_pi_lt_iff e).2 fun i => (dist_eq_norm _ _).trans_lt (a i)))⟩
lemma aux_sym_1786 {σ : aux_sym_5908} (h : σ ∈ u.G b) : σ ∈ u.G ∅ := ⟨h.1, h.2.1, by simp⟩
lemma aux_lem_4789 (r : u.aux_sym_96 ∅ ρ) (a : u.aux_sym_1701 b) : u.aux_sym_96 b ρ := ⟨a, r.2.1, fun σ s τ t => r.2.2.1 σ (aux_sym_1786 s) τ (aux_sym_1786 t),
  fun ε e => (r.2.2.2 ε e).imp fun _ h => ⟨h.1, fun σ s => h.2 σ (aux_sym_1786 s)⟩⟩
lemma aux_eq_lem_11945 (r : u.aux_sym_96 ∅ ρ) (j : ℕ) : ∃ b, u.aux_sym_1701 b ∧ ∀ σ ∈ u.G ∅, (∀ a ∈ b, σ a = a) → aux_sym_3555 j (ρ σ) = 1 :=
  (r.2.2.2 _ (zpow_pos (Nat.cast_pos.2 hp.out.pos) (-j : ℤ))).imp fun _ h => ⟨h.1, fun σ s f =>
    (norm_iff_lem_12.2 fun k k' => (h.2 σ s f k k').le).trans (map_one _)⟩
omit hp in
lemma aux_lem_11961 {g : aux_sym_5046 D.n ℂ} (i : IsUnit g) (a : aux_sym_10576 D.L g) (e : g * ad D.L ℂ θ = ad D.L ℂ θ' * g) : θ' = g *ᵥ θ :=
  aux_injective_lem_139 D.mem (i.mul_right_cancel (e.symm.trans (a θ)))
lemma aux_sym_1508 (s : AuxNs3605 S) (r : u.aux_sym_96 ∅ ρ) (a : ∀ σ ∈ u.G ∅, aux_sym_10576 D.L (ρ σ)) : ∃ θ, S u ρ = ad D.L ℂ θ := by
  have aux_sym_5830 : ∀ {R : Type} [CommRing R] (j : ℚ_[p] →+* R) (A : aux_sym_5046 D.n R) i k l, ev j ((mvPolynomialX _ _ _ * ad D.L _ (Pi.single i 1) -
      ad D.L _ (mvPolynomialX _ _ _ *ᵥ Pi.single i 1) * mvPolynomialX _ _ _ : aux_sym_5046 D.n _) k l) A =
      (A * ad D.L R (Pi.single i 1) - ad D.L R (A *ᵥ Pi.single i 1) * A) k l := fun j A i k l => by
    change (MvPolynomial.eval₂Hom j fun i : Fin D.n × Fin D.n => A i.1 i.2).mapMatrix _ k l = _
    have : (MvPolynomial.eval₂Hom j fun i : Fin D.n × Fin D.n => A i.1 i.2).mapMatrix (mvPolynomialX _ _ _) = A :=
      Matrix.ext fun k l => MvPolynomial.eval₂Hom_X' j (fun i : Fin D.n × Fin D.n => A i.1 i.2) (k, l)
    rw [map_sub, map_mul, map_mul, aux_eq_lem_10227, aux_eq_lem_10227, aux_eq_lem_2050, aux_sym_10830, this]
  have aux_sym_5336 : ∀ i, ad D.L ℂ (S u ρ *ᵥ Pi.single i 1) = S u ρ * ad D.L ℂ (Pi.single i 1) - ad D.L ℂ (Pi.single i 1) * S u ρ := fun i =>
    (sub_eq_zero.1 (Matrix.ext fun k l => by
      have t := s.loc u ∅ ρ _ r (fun σ m => (aux_sym_5830 _ _ i k l).trans (congrFun (congrFun (sub_eq_zero.2
        (aux_lem_29620 PadicInt.Coe.ringHom (a σ m) _)) k) l)) 2
      generalize S u ρ = Θ at t ⊢
      have e : ∀ A B E : aux_sym_5046 D.n (Polynomial ℂ), ∀ x : Polynomial ℂ, (1 + x • A) * E - (E + x • B) * (1 + x • A) =
          x • (A * E - E * A - B) - x ^ 2 • (B * A) := fun A B E x => by
        simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module
      rw [aux_sym_5830, show ∑ i ∈ Finset.range 2, (Polynomial.X : Polynomial ℂ) ^ i • (((i.factorial : ℂ)⁻¹ • Θ ^ i).map Polynomial.C) =
        1 + (Polynomial.X : Polynomial ℂ) • Polynomial.C.mapMatrix Θ by simp [Finset.sum_range_succ], add_mulVec, one_mulVec, smul_mulVec, aux_sym_5935, aux_sym_8511,
        e, ← aux_sym_10830 Polynomial.C, ← aux_eq_lem_2050, ← aux_eq_lem_10227, ← aux_eq_lem_10227, ← map_mul, ← map_mul, ← map_sub, ← map_sub] at t
      exact (Polynomial.coeff_C_zero.symm.trans (Polynomial.coeff_X_mul _ 0).symm).trans
        (Polynomial.X_pow_dvd_iff.1 ((dvd_sub_left (dvd_mul_right _ _)).1 t) 1 one_lt_two))).symm
  refine eq_of_matrix_lem_467 D.mem fun x => ?_
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, sum_eq_of_finset_lem_161, aux_sym_8511, aux_sym_5336, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc]
omit hp in
lemma aux_sym_9322 {A : aux_sym_5046 n ℤ} {α : aux_sym_5046 n ℚ} {q : ℚ} (q0 : q ≠ 0) (h : aux_sym_3395 A = q • α) : A.det = 0 ↔ α.det = 0 := by
  rw [← Int.cast_eq_zero (α := ℚ), Int.cast_det, show A.map _ = q • α from h, det_smul, mul_eq_zero, or_iff_right (pow_ne_zero _ q0)]
lemma aux_sym_8784 (fn : auxDef_5492) {σ : aux_sym_5908} {α : aux_sym_5046 D.n ℚ} {A : aux_sym_5046 D.n ℤ} {q : ℚ} (hA : aux_sym_3395 A = q • α) (i : D.Hom D α) {a a' : aux_sym_5046 D.n ℤ_[p]}
    (m : aux_sym_7954 C σ y y a) (m' : aux_sym_7954 C σ (aux_sym_4062 α *ᵥ y) (aux_sym_4062 α *ᵥ y) a') :
    ∃ β B, aux_sym_3395 B = q • β ∧ D.Hom D β ∧ aux_sym_4062 α *ᵥ y = aux_sym_4062 β *ᵥ y ∧ a' * aux_decl_54 A = aux_decl_54 B * a := by
  obtain ⟨w, k, r⟩ := mk_iff.1 m
  obtain ⟨w', k', r'⟩ := mk_iff.1 m'
  obtain ⟨v, k₁, o⟩ := C.inv _ _ _ _ k
  obtain ⟨β, j, ⟨d, A₀, B₀, d0, h1, h2, l⟩, e⟩ := fn D D C C σ α y y _ w w' i k k'
  have c : AuxNs6696 w := (C.wf _ _ _ _ k).2.2.2.1
  have c' : AuxNs6696 w' := (C.wf _ _ _ _ k').2.2.2.1
  have e1 := aux_sym_3133 l
  rw [aux_eq_lem_308 w' fun _ => A₀, aux_eq_lem_308 (fun _ => B₀) w, aux_lem_10617, aux_lem_10617, aux_sym_3395, aux_sym_3395, h1, h2, map_smul, map_smul, mul_smul_comm, smul_mul_assoc,
    aux_decl_336 d0] at e1
  have e2 : aux_sym_41 (fun N => w' N * A) = aux_sym_7848 (q • β) * aux_sym_41 w := by
    rw [aux_eq_lem_308 w' fun _ => A, aux_lem_10617, hA, map_smul, map_smul, mul_smul_comm, smul_mul_assoc, e1]
  obtain ⟨B, hB⟩ := aux_eq_lem_8362 ((c'.mul (.const A)).mul (C.wf _ _ _ _ k₁).2.2.2.1) (β := q • β) (by
    rw [aux_eq_lem_308 (fun N => w' N * A) v, e2, mul_assoc, ← aux_eq_lem_308, aux_sym_3133 (v := fun _ => 1) fun N p => aux_lem_21845 (o N p), aux_lem_25729, mul_one])
  rw [hB, ← aux_lem_10617, ← aux_eq_lem_308] at e2
  exact ⟨β, B, hB.symm, j, e, aux_eq_lem_15306 fun j => by
    rw [map_mul, map_mul, r, r', aux_eq_lem_4113, aux_eq_lem_4113, ← map_mul, ← map_mul]
    exact aux_lem_1067.1 ((aux_iff_lem_1224 (c'.mul (.const A)) ((AuxNs6696.const B).mul c)).2 e2 _ aux_decl_188)⟩
lemma aux_sym_8524 (fn : auxDef_5492) (s : AuxNs3605 S) {q : ℕ} {α : aux_sym_5046 D.n ℚ} (h : AuxNs6498.aux_sym_10430 D D q α) (v : Val C S u y θ) (v' : Val C S u (AuxNs6498.aux_sym_79 α y) θ') :
    θ' = α.map (Rat.castHom ℂ) *ᵥ θ := by
  classical
  obtain ⟨q0, i, α', -, -, e, d⟩ := h
  obtain ⟨⟨m, -⟩, ρ, k, r, t⟩ := v
  obtain ⟨-, ρ', k', r', t'⟩ := v'
  have aux_sym_1323 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
  obtain ⟨A, hA⟩ : ∃ A : aux_sym_5046 D.n ℤ, aux_sym_3395 A = (q : ℚ) • α := ⟨fun i j => (q * α i j).num, Matrix.ext fun i j =>
    Rat.coe_int_num_of_den_eq_one (d i j).1⟩
  have a0 := (isUnit_det_of_right_inverse e).ne_zero
  obtain ⟨K, hK⟩ := aux_sym_10665.P.aux_decl_373 (D := aux_sym_10665.P.aux_sym_8370 m)
  have aux_sym_2926 : ∀ β B, aux_sym_3395 B = (q : ℚ) • β → D.Hom D β → β.det ≠ 0 → ∀ i j, |(B i j : ℝ)| ≤ q * (K * (1 + ‖aux_sym_4062 β *ᵥ y‖)) :=
    fun β B h j z k l => by
    have : (B k l : ℝ) = q * aux_sym_4062 β k l := by simpa [aux_sym_4062] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun h k) l)
    rw [this, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hK (aux_sym_4062 β) ⟨(((Rat.castHom ℝ).map_det β).symm.trans_ne ((map_ne_zero _).2 z)).isUnit,
      (aux_eq_lem_6556 j :)⟩ k l).1 q.cast_nonneg
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (q * (K * (1 + ‖aux_sym_4062 α *ᵥ y‖)) + q * (K * (1 + ‖aux_sym_4062 α *ᵥ y‖))) (Nat.one_lt_cast.2 hp.out.one_lt)
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := aux_eq_lem_11945 r N
  obtain ⟨b', aux_sym_5404, aux_sym_9087⟩ := aux_eq_lem_11945 r' N
  have al : u.aux_sym_1701 (b ∪ b') := fun a h => (Finset.mem_union.1 h).elim (aux_sym_8407 a) (aux_sym_5404 a)
  have c := s.aux_sym_4255 u _ ρ ρ' (aux_decl_331 (aux_decl_54 A)) (aux_lem_4789 r al) (aux_lem_4789 r' al) fun σ g => by
    obtain ⟨β, B, h, j, e1, e2⟩ := aux_sym_8784 fn hA i (k σ (aux_sym_1786 g)) (k' σ (aux_sym_1786 g))
    have z : β.det ≠ 0 := fun z => a0 ((aux_sym_9322 aux_sym_1323 hA).1 (by
      have := congrArg det e2
      rwa [det_mul, det_mul, aux_decl_54, ← RingHom.map_det, ← RingHom.map_det, (aux_sym_9322 aux_sym_1323 h).2 z, map_zero, zero_mul,
        ((isUnit_iff_isUnit_det _).1 (aux_lem_3959 (k' σ (aux_sym_1786 g))).1).mul_right_eq_zero, eq_intCast, Int.cast_eq_zero] at this))
    have := congrArg (aux_sym_3555 N) e2
    rw [map_mul, map_mul, aux_sym_6691 σ (aux_sym_1786 g) fun a h => g.2.2 a (Finset.mem_union_left _ h),
      aux_sym_9087 σ (aux_sym_1786 g) fun a h => g.2.2 a (Finset.mem_union_right _ h), one_mul, mul_one, aux_eq_lem_4113, aux_eq_lem_4113] at this
    obtain rfl : A = B := sub_eq_zero.1 (Matrix.ext fun k l => Int.eq_zero_of_abs_lt_dvd (aux_lem_1067.2 this k l) (by
      have := ((abs_sub _ _).trans (add_le_add (aux_sym_2926 _ _ hA i a0 k l) (e1 ▸ aux_sym_2926 _ _ h j z k l :))).trans_lt hN
      exact_mod_cast this))
    rw [← aux_eq_lem_2783, ← aux_eq_lem_2783, e2]
  rw [t, t', show (aux_decl_331 (aux_decl_54 A)).map u.j = (q : ℂ) • α.map (Rat.castHom ℂ) from Matrix.ext fun k l =>
    (map_intCast (u.j.comp PadicInt.Coe.ringHom) _).trans (by
      simpa using congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun hA k) l)), smul_mul_assoc, mul_smul_comm] at c
  exact aux_lem_11961 (((isUnit_iff_isUnit_det α).2 a0.isUnit).map (Rat.castHom ℂ).mapMatrix) (aux_lem_29620 _ i.1)
    (smul_right_injective _ (Nat.cast_ne_zero.2 q0.ne') c)
lemma aux_eq_lem_14982 (s : AuxNs3605 S) {u' : aux_sym_10408 p} {τ : aux_sym_5908} {y' : aux_sym_3583 D.n ℝ} {a : aux_sym_5046 D.n ℤ_[p]} (i : AuxNs199 u u' τ) (m : aux_sym_7954 C τ y y' a)
    (v : Val C S u y θ) (v' : Val C S u' y' θ') : θ' = (aux_decl_331 a).map u'.j *ᵥ (τ.toRingHom ∘ θ) := by
  obtain ⟨-, ρ, k, r, t⟩ := v
  obtain ⟨-, ρ', k', r', t'⟩ := v'
  obtain ⟨b, m', e⟩ := aux_lem_4047 m
  have e' : ∀ c, a * (b * c) = c := fun c => by rw [← mul_assoc, mul_eq_one_comm.1 e, one_mul]
  have r1 : u'.aux_sym_96 ∅ fun σ => b * (ρ' σ * a) := ⟨r'.1, by simp only [r'.2.1, one_mul, e], fun σ g σ' g' => by
    simp only [r'.2.2.1 σ g σ' g', mul_assoc, e'], fun ε p => (norm_lt_lem_35 p).elim fun j q => (aux_eq_lem_11945 r' j).imp fun c h => ⟨h.1, fun σ g f =>
      q _ _ (by rw [map_mul, map_mul, h.2 σ g f, one_mul, ← map_mul, e])⟩⟩
  have c := s.aux_sym_4255 u' ∅ _ ρ' (aux_decl_331 a) r1 r' fun σ _ => by rw [← aux_eq_lem_2783, ← aux_eq_lem_2783, e']
  rw [s.nat u u' τ.toRingHom ∅ ∅ ρ _ i.1 (fun a => (i.2 a).2) r r1 fun σ g σ' g' h => aux_eq_lem_15964
    ((show τ⁻¹ * (σ' * τ) = σ from RingEquiv.ext fun z => τ.symm_apply_eq.2 (h ⟨z, trivial⟩ ⟨_, trivial⟩ rfl)) ▸
      aux_lem_581 (aux_lem_581 m (k' σ' g')) m' :) (k σ g), t, t', show (ad D.L ℂ θ).map τ.toRingHom = _ from aux_eq_lem_10227 τ.toRingHom θ] at c
  exact aux_lem_11961 ((aux_lem_3959 m).1.map (u'.j.comp PadicInt.Coe.ringHom).mapMatrix) (aux_lem_29620 (u'.j.comp PadicInt.Coe.ringHom) (aux_lem_3959 m).2) c

omit hp in
theorem aux_lem_4867 : auxDef_12881 := fun fn _ rep inr aux_sym_4327 D C p _ S s => by
  have ex : ∀ (u : aux_sym_10408 p) y, AuxNs243 C u.K y → ∃ θ, Val C S u y θ := fun u y h => by
    obtain ⟨ρ, k, r⟩ := (rep D C p).2.2 _ y h
    have r' : u.aux_sym_96 ∅ ρ := ⟨by simp [aux_sym_10408.aux_sym_1701], r.1, fun σ g τ g' => r.2.1 σ g.2.1 τ g'.2.1, fun ε e =>
      (r.2.2 ε e).imp fun b h => ⟨h.1, fun σ g => h.2 σ g.2.1⟩⟩
    exact (aux_sym_1508 s r' fun σ g => (aux_lem_3959 (k σ g.2.1)).2).imp fun θ e => ⟨h, ρ, fun σ g => k σ g.2.1, r', e⟩
  refine ⟨fun u y h => existsUnique_of_exists_of_unique (ex u y h) fun θ θ' ⟨_, ρ, k, r, t⟩ ⟨_, ρ', k', r', t'⟩ => aux_injective_lem_139 D.mem ?_,
    fun Q i => ⟨fun u u' τ y y' θ θ' a j m n v v' => ?_, fun u j α y θ θ' h n v v' => ?_, fun u y θ c η ⟨m, ρ, k, r, t⟩ n aux_sym_5940 => ?_⟩⟩
  · simpa [t, t'] using s.aux_sym_4255 u ∅ ρ ρ' 1 r r' fun σ g => by rw [aux_eq_lem_15964 (k σ g) (k' σ g), one_mul, mul_one]
  · rw [aux_eq_lem_14982 s j m v v', n Q i, ← aux_sym_5461]; rfl
  · rw [aux_sym_8524 fn s h v v', n Q i]
  obtain ⟨π, hπ⟩ := (aux_sym_5248 D.L ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (aux_injective_lem_139 D.mem))
  obtain ⟨P, hP⟩ : ∃ P : aux_sym_7951 D.n ℂ, ∀ θ, eval (fun i => ad D.L ℂ θ i.1 i.2) P = aeval θ Q :=
    ⟨aeval (fun l => ∑ i, X i * .C (π (single i.1 i.2 1) l)) Q, fun θ => (aux_sym_5461 _ _ _).trans (congrArg (aeval · Q) (funext fun l => by
      refine Eq.trans ?_ (congrFun ((congrArg π (matrix_eq_sum_single _).symm).trans (LinearMap.congr_fun hπ θ)) l)
      simp only [Function.comp_apply, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, Fintype.sum_prod_type, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrFun ((π.map_smul _ _).symm.trans
        (congrArg π ((smul_single _ _ _ _).trans (congrArg _ (mul_one _))))) l))⟩
  obtain ⟨ε, e0, he⟩ := aux_sym_1859 u.v.ν P (fun i => ad D.L ℂ θ i.1 i.2) aux_sym_5940
  obtain ⟨η', e1, h1⟩ := s.aux_sym_1859 u ∅ ρ r ε e0
  obtain ⟨ε', e2, h2⟩ := aux_sym_4327 D C p u.v y c η' m.1 n e1
  refine ⟨ε', e2, fun y' θ' v h => ?_⟩
  obtain ⟨γ, g, h3⟩ := h2 y' v.1.1 h
  obtain ⟨θ₁, v₁⟩ := ex u (aux_sym_47 γ y') ⟨aux_sym_3705 g v.1.1, v.1.2.1, fun i j => (aux_lem_26092 (aux_lem_1605 (aux_sym_5404 C) g v.1.1) j i).symm ▸ v.1.2.2 i j⟩
  have q := aux_sym_8524 (α := AuxNs6498.aux_sym_3395 γ.1) fn s ⟨one_pos, (aux_lem_10051 g).2.2, _, (aux_lem_10051 (inv_mem g)).2.2, (aux_eq_lem_10532 γ).2, (aux_eq_lem_10532 γ).1, fun i j =>
    ⟨by simp, by simp [aux_sym_5088]⟩⟩ v ((aux_eq_lem_7574 γ y').symm ▸ v₁ :)
  obtain ⟨-, ρ₁, k₁, r₁, t₁⟩ := v₁
  rw [← (inr D C p).1 γ g Q i _ (Rat.castHom ℂ) θ', ← q, ← hP, ← hP]
  exact he _ fun i => by simpa only [t, t₁, Matrix.sub_apply] using h1 ρ₁ r₁ (fun σ g => h3 σ _ _ g.1 (k σ g) (k₁ σ g)) i.1 i.2

end aux_sym_6671.AuxNs2111.M
