import Proofs.Matrix.MatrixSubmoduleLinearMap95
import Proofs.Matrix.MatrixLinearMapComplexEq10

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_5412
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs64 aux_sym_6671.aux_sym_3000.Q aux_sym_6671.AuxNs64.aux_sym_5908
open aux_sym_6671.aux_sym_2902.AuxStruct26 (aux_eq_lem_7136 aux_lem_3805)
open aux_sym_6671.aux_sym_2902 (aux_sym_3395 aux_sym_6933 aux_lem_4726 aux_lem_30736 aux_sym_6724 aux_lem_1067 AuxNs6696)
open aux_sym_6671.AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_decl_38 aux_sym_79 aux_sym_6058)
variable {D : AuxStruct54} {p d n i : ℕ} {v : aux_sym_360 p} {V : ValuationSubring ℂ} {𝔱 : aux_sym_5898 D.n}

theorem aux_lem_4247 (hp : p.Prime) (v : aux_sym_360 p) {z : ℤ} (k : ℕ) : ∀ x : ℚ, p ^ k * x = z → (x : ℂ) ∈ v.V → ∃ y : ℤ, x = y := by
  induction k with
  | zero => exact fun x h _ => ⟨z, by simpa using h⟩
  | succ k j =>
    intro x h m
    obtain ⟨y, e⟩ := j (p * x) (by rw [← h]; ring) (by push_cast; exact mul_mem (natCast_mem _ p) m)
    by_cases c : (p : ℤ) ∣ y
    · obtain ⟨y, rfl⟩ := c
      exact ⟨y, mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (by exact_mod_cast e)⟩
    have a := eq_of_prime_coprime_lem_2 (v := v) hp ((Nat.Prime.coprime_iff_not_dvd hp).2 (mt Int.natCast_dvd.2 c)).symm
    have b : (y.natAbs : ℂ) = p * (y.sign * x) := by
      rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_mul, ← Rat.cast_intCast y, ← e]; push_cast; ring
    rw [b, map_mul] at a
    exact (a.not_lt (mul_lt_one_of_lt_of_le v.lt ((v.V.valuation_le_one_iff _).2 (mul_mem (intCast_mem _ _) m)))).elim
def aux_sym_664 (V : ValuationSubring ℂ) (n : ℕ) : Subring (aux_sym_5046 n ℚ) := (aux_sym_7961 V n).comap (Rat.castHom ℂ).mapMatrix
theorem aux_sym_874 (A : aux_sym_5046 n ℤ) : aux_sym_3395 A ∈ aux_sym_664 V n := aux_mem_lem_2054 A
theorem aux_sym_6886 {c : ℚ} {X : aux_sym_5046 n ℚ} (h : (c : ℂ) ∈ V) (k : X ∈ aux_sym_664 V n) : c • X ∈ aux_sym_664 V n := iff_of_complex_lem_75.2 fun a b =>
  (Rat.cast_mul c (X a b)).symm.subst (motive := (· ∈ V)) (mul_mem h (iff_of_complex_lem_75.1 k a b))
theorem aux_sym_9911 (hp : p.Prime) (c : d.Coprime p) (k : ℕ) : ((k / d : ℚ) : ℂ) ∈ v.V := (v.V.valuation_le_one_iff _).1 (by
  push_cast; rw [map_div₀, eq_of_prime_coprime_lem_2 hp c, div_one]; exact (v.V.valuation_le_one_iff _).2 (natCast_mem _ k))
theorem aux_sym_9676 (hp : p.Prime) (v : aux_sym_360 p) (aux_sym_838 : Nat.Coprime 3 p) {u w : ℕ → aux_sym_5046 n ℤ} {α α' θ θ' β : aux_sym_5046 n ℚ} {A₁ A₂ T₁ T₂ B : aux_sym_5046 n ℤ}
    (l : aux_sym_5838 u w α β) (aux_sym_1945 : AuxNs6696 u) (aux_sym_4323 : AuxNs6696 w) (aux_sym_9490 : aux_sym_2711 3 (w 3) 1) (u1 : ∀ M : ℕ, M.Coprime p → aux_sym_2711 M (u M) 1)
    (aux_sym_1850 : ∀ N, 0 < N → ∃ U, aux_sym_2711 N (u N * U) 1) (a₁ : aux_sym_3395 A₁ = ((p ^ i : ℕ) : ℚ) • α) (a₂ : aux_sym_3395 A₂ = ((p ^ i : ℕ) : ℚ) • α') (aux_sym_1895 : α * α' = 1)
    (t₁ : aux_sym_3395 T₁ = (d : ℚ) • θ) (t₂ : aux_sym_3395 T₂ = (d : ℚ) • θ') (c : d.Coprime p)
    (b : (d : ℚ) • (θ - aux_sym_3395 (u (p ^ (2 * i + 1)))) = (p ^ (2 * i + 1) : ℚ) • aux_sym_3395 B) (η : Eqv p 3 (α * (θ * α' * θ')) 1) :
    ∃ G, aux_sym_3395 G = β * (θ * α' * θ') ∧ aux_sym_2711 3 G 1 := by
  obtain ⟨d₀, A₀, B₀, d0, a₀, b₀, l⟩ := l
  obtain ⟨e, d₁, c₁, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd d0.ne' p hp.ne_one
  replace c₁ := ((Nat.Prime.coprime_iff_not_dvd hp).2 c₁).symm
  have aux_sym_1498 : ∀ {k : ℕ}, k.Coprime p → 0 < k := fun h => Nat.pos_of_ne_zero (by rintro rfl; exact hp.ne_one (by simpa using h))
  have z₁ : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (aux_sym_1498 c₁).ne'
  have z : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (aux_sym_1498 c).ne'
  have zp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have k : ∀ N, 0 < N → ∃ W, aux_sym_3395 (w N) * α = β * aux_sym_3395 (u N) + ((N : ℚ) / (p ^ e * d₁)) • aux_sym_3395 W := fun N h => (aux_lem_24915 (l N h)).imp fun W t => by
    rw [aux_eq_lem_7136, aux_eq_lem_7136, show aux_sym_3395 A₀ = _ from a₀, show aux_sym_3395 B₀ = _ from b₀, mul_smul_comm, smul_mul_assoc, ← smul_sub] at t
    rw [div_eq_inv_mul, mul_smul, ← t, Nat.cast_mul, Nat.cast_pow, inv_smul_smul₀ (by positivity), add_sub_cancel]
  have aux_sym_1749 : β = ((p : ℚ) ^ e * d₁)⁻¹ • aux_sym_3395 B₀ := by rw [show aux_sym_3395 B₀ = _ from b₀, Nat.cast_mul, Nat.cast_pow, inv_smul_smul₀ (by positivity)]
  have h1 : Eqv p 3 (β * (θ * α' * θ')) 1 := by
    have cN := (aux_sym_838.mul_left c₁).mul_left (c.pow_left 2)
    obtain ⟨W, t⟩ := k _ (aux_sym_1498 cN)
    obtain ⟨W', t'⟩ := aux_lem_24915 (u1 _ cN)
    refine aux_lem_4045 (aux_lem_5075 ⟨e + i, (B₀ * W' + W) * (T₁ * A₂ * T₂), ?_⟩) (aux_lem_4045 (aux_lem_1844 (aux_lem_8752 (w (3 * d₁ * d ^ 2))) η)
      (by rw [mul_one, ← aux_sym_1308]; exact aux_lem_14416 ((aux_lem_11859 aux_sym_4323 (aux_sym_1498 cN) ⟨d₁ * d ^ 2, by ring⟩).1 aux_sym_9490)))
    rw [← mul_assoc _ α, ← sub_mul, t, sub_eq_iff_eq_add.1 t', aux_sym_1308, show AuxNs6498.aux_sym_3395 _ = (aux_sym_3395 (B₀ * W') + aux_sym_3395 W) * aux_sym_3395 (T₁ * A₂ * T₂) from
      (aux_eq_lem_7136 _ _).trans (congrArg (· * _) ((Int.castRingHom ℚ).mapMatrix.map_add _ _)), aux_eq_lem_7136, aux_eq_lem_7136, aux_eq_lem_7136, t₁, t₂, a₂, mul_add β,
      mul_one, add_right_comm, add_sub_cancel_right, aux_sym_1749]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, smul_add, smul_smul]
    congr 2 <;> (push_cast; field_simp; ring)
  have h2 : β * (θ * α' * θ') ∈ aux_sym_664 v.V n := by
    have aux_sym_3759 := pow_pos hp.pos (e + (2 * i + 1))
    obtain ⟨W, t⟩ := k _ aux_sym_3759
    obtain ⟨U, s⟩ := aux_sym_1850 _ aux_sym_3759
    obtain ⟨W₂, s⟩ := aux_lem_24915 s
    obtain ⟨W₃, r⟩ := aux_lem_24915 (aux_sym_1945 _ _ aux_sym_3759 (pow_dvd_pow p (Nat.le_add_left (2 * i + 1) e)))
    set U₀ := aux_sym_3395 (u (p ^ (e + (2 * i + 1))))
    set w₀ := w (p ^ (e + (2 * i + 1)))
    replace t : β * U₀ = aux_sym_3395 w₀ * α - (((p ^ (2 * i + 1) : ℕ) : ℚ) / d₁) • aux_sym_3395 W := by
      rw [t, eq_sub_iff_add_eq]; congr 2; push_cast; field_simp; ring
    have q : ((p ^ i : ℕ) : ℚ) • β = (aux_sym_3395 w₀ * aux_sym_3395 A₁ - (((p ^ (3 * i + 1) : ℕ) : ℚ) / d₁) • aux_sym_3395 W) * aux_sym_3395 U -
        (((p ^ (3 * i + 1) : ℕ) : ℚ) / d₁) • (aux_sym_3395 B₀ * aux_sym_3395 W₂) := by
      rw [aux_eq_lem_7136, aux_sym_1308, sub_eq_iff_comm] at s
      rw [← mul_one β, ← s, mul_sub, ← mul_assoc, t, a₁, show aux_sym_3395 B₀ = _ from b₀]
      simp only [smul_mul_assoc, mul_smul_comm, sub_mul, smul_sub, smul_smul]
      congr 2; congr 1
      all_goals (push_cast; field_simp; ring)
    have y : θ = U₀ + (p ^ (2 * i + 1) : ℚ) • ((((1 : ℕ) : ℚ) / d) • aux_sym_3395 B + aux_sym_3395 W₃) := by
      rw [smul_add, smul_comm, ← b, ← Nat.cast_pow, ← r, smul_smul, Nat.cast_one, one_div_mul_cancel z, one_smul]; abel
    have : β * (θ * α' * θ') = (aux_sym_3395 w₀ - (((p ^ (i + 1) : ℕ) : ℚ) / d₁) • (aux_sym_3395 W * aux_sym_3395 A₂) + (((p : ℕ) : ℚ) / (1 : ℕ)) •
        (((p ^ i : ℕ) : ℚ) • β * ((((1 : ℕ) : ℚ) / d) • aux_sym_3395 B + aux_sym_3395 W₃) * aux_sym_3395 A₂)) * ((((1 : ℕ) : ℚ) / d) • aux_sym_3395 T₂) := by
      generalize (((1 : ℕ) : ℚ) / d) • aux_sym_3395 B + aux_sym_3395 W₃ = X at y
      rw [t₂, smul_smul _ (d : ℚ), Nat.cast_one, one_div_mul_cancel z, one_smul, ← mul_assoc, ← mul_assoc, y, mul_add, t, add_mul, sub_mul,
        mul_assoc _ α, aux_sym_1895, mul_one, a₂]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 3; congr 1
      all_goals (push_cast; field_simp; ring)
    rw [this, q]
    exact mul_mem (add_mem (sub_mem (aux_sym_874 _) (aux_sym_6886 (aux_sym_9911 hp c₁ _) (mul_mem (aux_sym_874 _) (aux_sym_874 _)))) (aux_sym_6886 (aux_sym_9911 hp (Nat.coprime_one_left p) _)
      (mul_mem (mul_mem (sub_mem (mul_mem (sub_mem (mul_mem (aux_sym_874 _) (aux_sym_874 _)) (aux_sym_6886 (aux_sym_9911 hp c₁ _) (aux_sym_874 _))) (aux_sym_874 _)) (aux_sym_6886 (aux_sym_9911 hp c₁ _)
        (mul_mem (aux_sym_874 _) (aux_sym_874 _)))) (add_mem (aux_sym_6886 (aux_sym_9911 hp c _) (aux_sym_874 _)) (aux_sym_874 _))) (aux_sym_874 _)))) (aux_sym_6886 (aux_sym_9911 hp c _) (aux_sym_874 _))
  obtain ⟨j, Z, t⟩ := id h1
  choose G hG using fun a b => aux_lem_4247 hp v (z := 3 * Z a b) j _ ((congrFun₂ t a b).trans (by simp)) (iff_of_complex_lem_75.1 ((aux_sym_664 v.V n).sub_mem h2 (one_mem _)) a b)
  have : aux_sym_3395 (of G + 1) = β * (θ * α' * θ') := ((Int.castRingHom ℚ).mapMatrix.map_add _ _).trans
    (eq_sub_iff_add_eq.1 (Matrix.ext fun a b => (hG a b).symm.trans (by rw [map_one])))
  exact ⟨_, this, of_coprime_lem_14 aux_sym_838 (by rwa [this, aux_sym_1308])⟩
theorem aux_sym_4759 {G : aux_sym_5046 D.n ℤ} (h : D.Hom D (aux_sym_3395 G)) (c : aux_sym_2711 3 G 1) : D.AuxNs199 D (aux_sym_3395 G) := ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2
  (Ne.isUnit fun z => by
    have := congrArg det (aux_lem_1067.1 c)
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, map_one, det_one,
      Int.cast_eq_zero.1 ((Int.cast_det G).trans z), map_zero] at this
    exact absurd this (by decide)))).trans (Fintype.card_fin _), rfl, h⟩
theorem of_prime_coprime_lem_6 (fn : auxDef_5492) (hp : p.Prime) {C : D.AuxNs171} {σ c u δ} (n : C.AuxNs1714 σ c c u) (h : D.Hom D δ) (f : aux_sym_79 δ c = c)
    (u1 : ∀ M : ℕ, M.Coprime p → aux_sym_2711 M (u M) 1) : aux_sym_5838 u u δ δ := by
  obtain ⟨β, -, ⟨d, A, B, d0, a, -, l⟩, -⟩ := fn D D C C σ δ c c c u u h n (f.symm ▸ n : C.AuxNs1714 σ (aux_sym_79 δ c) c u)
  obtain rfl : A = B := sub_eq_zero.1 (Matrix.ext fun i j => by
    have c := u1 (p * ((A - B) i j).natAbs + 1) (by simp)
    have := aux_lem_30736 (aux_sym_6724 (aux_lem_4726 c) aux_sym_6933) (aux_lem_30736 (l _ (Nat.succ_pos _)) (aux_sym_6724 aux_sym_6933 c))
    rw [Matrix.one_mul, Matrix.mul_one] at this
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (this i j) (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hp.pos)))
  exact ⟨d, A, A, d0, a, a, l⟩
theorem aux_mem_lem_2777 (t1 : auxDef_10135) {C : D.AuxNs171} {σ c u} (b : aux_sym_6058 D c 𝔱) (n : C.AuxNs1714 σ c c u) : ∀ a ∈ 𝔱, aux_sym_2902.aux_sym_6097 u a a := fun a m => by
  have e : aux_sym_7755 (fun i => (((∏ i, (a i).den : ℕ) : ℚ) * a i).num) = ((∏ i, (a i).den : ℕ) : ℚ) • a := funext fun i =>
    Rat.coe_int_num_of_den_eq_one (aux_lem_460 (by simp) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  refine ⟨_, _, _, Finset.prod_pos fun i _ => (a i).pos, e, e, fun N h i => t1 D C σ c u n _ ?_ N i h⟩
  rw [e]
  refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ aux_sym_8218 _ = 0) ?_ (by simp [aux_eq_zero_lem_1359])
    (fun _ _ _ _ s t => by rw [aux_sym_5935, add_mulVec, s, t, add_zero]) (fun _ _ _ s => by rw [aux_sym_8511, smul_mulVec, s, smul_zero]) b.1.2.2
  rintro _ ⟨x, r, rfl⟩
  have : ad D.L ℝ (aux_sym_8218 x) = (ad D.L ℚ x).map (Rat.castHom ℝ) := by ext; simp [ad, aux_sym_8218, Matrix.sum_apply]
  exact funext fun j => (this ▸ ((Rat.castHom ℝ).map_mulVec _ _ j).symm :
    _ = Rat.castHom ℝ _).trans (by rw [(b.2.1 x).1 r _ (𝔱.smul_mem _ m)]; simp)
theorem aux_eq_lem_2458 {θ : aux_sym_5046 D.n ℚ} (h : ∀ a ∈ 𝔱, θ *ᵥ a = a) {x} (m : x ∈ aux_sym_13 𝔱) : aux_decl_38 θ *ᵥ x = x :=
  (Submodule.span_le (p := LinearMap.eqLocus (aux_decl_38 θ).mulVecLin .id)).2 (by
    rintro _ ⟨a, r, rfl⟩
    exact funext fun j => by simpa [aux_sym_135, aux_sym_8218, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℂ) (congrFun (h a r) j)) m
theorem complex_sum_eq_lem_75 {ι : Type} [Fintype ι] (e : Module.Basis ι ℂ (aux_sym_3583 n ℂ)) (a : ∀ i j, IsAlgebraic ℚ (e i j)) : ∃ N : ι → Fin n → ℂ,
    (∀ i b, IsAlgebraic ℚ (N i b)) ∧ ∀ (Δ : aux_sym_5046 n ℂ) a b, Δ a b = ∑ i, (Δ *ᵥ e i) a * N i b := by
  let ε := e.indexEquiv (Pi.basisFun ℂ (Fin n))
  let M : aux_sym_5046 n aux_sym_4014 := of fun b j => ⟨e (ε.symm j) b, mem_algebraicClosure_iff.2 (a _ _)⟩
  have u := (isUnit_iff_isUnit_det ((algebraMap aux_sym_4014 ℂ).mapMatrix M)).1 (linearIndependent_cols_iff_isUnit.1
    (e.linearIndependent.comp _ ε.symm.injective))
  rw [← RingHom.map_det] at u
  refine ⟨fun i b => M⁻¹ (ε i) b, fun i b => mem_algebraicClosure_iff.1 (M⁻¹ (ε i) b).2, fun Δ a b => ?_⟩
  conv_lhs => rw [← mul_one Δ, ← map_one (algebraMap aux_sym_4014 ℂ).mapMatrix, ← mul_nonsing_inv M (Ne.isUnit fun z => u.ne_zero
    (by rw [z, map_zero])), map_mul, ← mul_assoc, mul_apply, ← ε.sum_comp]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun j => (Δ *ᵥ e j) a * _) (ε.symm_apply_apply i)
theorem aux_sym_8623 {A : aux_sym_5046 n ℂ} {x : aux_sym_3583 n ℂ} (h : ∀ a b, V.valuation (A a b) < 1) (k : ∀ a, x a ∈ V) (a) : V.valuation ((A *ᵥ x) a) < 1 :=
  V.valuation.map_sum_lt (s := .univ) (f := fun b => A a b * x b) one_ne_zero fun b _ => (map_mul _ _ _).trans_lt
    (mul_lt_one_of_lt_of_le (h a b) ((V.valuation_le_one_iff _).2 (k b)))
theorem lt_of_det_complex_lem_2 {A P : aux_sym_5046 n ℂ} {l : Fin n → ℂ} {ω : ℂ} (u : P.det ≠ 0) (e : A * P = P * diagonal l)
    (h : ∀ b c, V.valuation (A b c - if b = c then ω else 0) < 1) (j) : V.valuation (l j - ω) < 1 := by
  obtain ⟨b, -, m⟩ := Finset.univ.exists_max_image (fun b => V.valuation (P b j)) ⟨j, Finset.mem_univ _⟩
  have z : P b j ≠ 0 := fun z => u (det_eq_zero_of_column_eq_zero j fun a => by simpa [z] using m a (Finset.mem_univ _))
  have := aux_sym_8623 (A := of fun b c => A b c - if b = c then ω else 0) (x := fun a => P a j / P b j) h (fun a =>
    (V.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (m a (Finset.mem_univ _)) zero_le)) b
  have e := congrFun₂ e b j
  rw [mul_diagonal, mul_apply] at e
  convert this using 2
  simp [mulVec, dotProduct, sub_mul, ← mul_div_assoc, sub_div, ← Finset.sum_div, e, z]
variable (ρ : aux_sym_9152 D 𝔱)
theorem aux_sym_1808 (k) : ad D.L ℂ (Complex.I • aux_sym_135 D.y₀) *ᵥ ρ.e k = (if k.1 ∈ Set.range ρ.J then 1 - (k.2.1 : ℂ) else 0) • ρ.e k := by
  rw [ρ.aux_sym_1338, sum_eq_of_finset_lem_161, sum_mulVec]
  simp only [ρ.wt, ← Finset.sum_smul]
  split_ifs with h
  · obtain ⟨j, h⟩ := h; simp [← h]
  · rw [Finset.sum_eq_zero fun j _ => if_neg fun z => h ⟨j, z⟩]
theorem aux_sym_1733 (k) : D.aux_sym_905 D.y₀ *ᵥ ρ.e k = (-Complex.I * if k.1 ∈ Set.range ρ.J then 1 - (k.2.1 : ℂ) else 0) • ρ.e k := by
  rw [mul_smul, ← aux_sym_1808, aux_sym_8511, smul_mulVec, smul_smul]; simp [AuxStruct54.aux_sym_905]
theorem aux_sym_130 {k : Fin ρ.r × Fin 3} (h : k.1 ∉ Set.range ρ.J) : auxDef_8242 D (ρ.e k) := fun y m => by
  obtain ⟨Ω, c, s⟩ := complex_eq_lem_255 (e := ρ.e) ρ.wt fun σ => if σ = k.1 then 1 else 0
  have q : Ω * Ω = Ω := aux_eq_lem_4159 ρ.e fun j => by rw [← mulVec_mulVec, s, mulVec_smul, s]; split_ifs <;> simp
  have aux_sym_1945 : ∀ y ∈ D.X, D.aux_sym_905 y ^ 3 = -D.aux_sym_905 y := fun y m => complex_eq_lem_155 (connectedComponentIn_subset _ _ m)
  have z : ∀ y ∈ D.X, (1 + Ω * D.aux_sym_905 y ^ 2) * (Ω * D.aux_sym_905 y) = 0 := fun y m => by
    rw [add_mul, one_mul, mul_assoc, ← mul_assoc _ Ω, ← ((show Commute Ω (D.aux_sym_905 y) from c _).pow_right 2).eq, mul_assoc, ← pow_succ, aux_sym_1945 y m,
      ← mul_assoc, q, mul_neg, add_neg_cancel]
  have aux_sym_1889 : ∀ y ∈ D.X, (1 + Ω * D.aux_sym_905 y ^ 2) * (1 + Ω * D.aux_sym_905 y ^ 2) = 1 + Ω * D.aux_sym_905 y ^ 2 := fun y m => by
    rw [mul_add, mul_one, add_eq_left]; nth_rw 2 [pow_two]; rw [← mul_assoc Ω, ← mul_assoc, z y m, zero_mul]
  let f : aux_sym_3583 D.n ℝ → ℂ := fun y => (1 + Ω * D.aux_sym_905 y ^ 2).det
  have : det _ = det _ := isPreconnected_connectedComponentIn.constant_of_mapsTo (f := f)
    (Set.toFinite ({0, 1} : Set ℂ)).isDiscrete (Continuous.continuousOn (by unfold f AuxStruct54.aux_sym_905 ad aux_sym_135; fun_prop)) (fun y m =>
      IsIdempotentElem.iff_eq_zero_or_one.1 ((det_mul _ _).symm.trans (congrArg det (aux_sym_1889 y m)))) m
    (mem_connectedComponentIn D.mem)
  have z₀ : Ω * D.aux_sym_905 D.y₀ = 0 := aux_eq_lem_4159 ρ.e fun j => by
    rw [← mulVec_mulVec, aux_sym_1733, mulVec_smul, s, zero_mulVec]
    by_cases t : j.1 = k.1
    · rw [t, if_neg h, mul_zero, zero_smul]
    · rw [if_neg t, zero_smul, smul_zero]
  rw [pow_two (D.aux_sym_905 D.y₀), ← mul_assoc, z₀, zero_mul, add_zero, det_one] at this
  have := ((isUnit_iff_isUnit_det _).2 (this ▸ isUnit_one)).mul_right_eq_zero.1 (z y m)
  rw [← one_smul ℂ (ρ.e k), ← if_pos (t := (1 : ℂ)) (e := 0) (rfl : k.1 = k.1), ← s, mulVec_mulVec, AuxStruct54.aux_sym_905, ← c]
  exact (congrArg (· *ᵥ _) this).trans (zero_mulVec _)
theorem aux_sym_5243 {g g' : aux_sym_5046 D.n ℂ} (a : aux_sym_10576 D.L g) (e : g * g' = 1) {σ} {l l' : ℂ} (h : g *ᵥ ρ.e (σ, 0) = l • ρ.e (σ, 0))
    (h' : g *ᵥ ρ.e (σ, 2) = l' • ρ.e (σ, 2)) : l * l' = 1 := by
  have z : ρ.e (σ, 0) ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ ρ.e (σ, 2) ≠ 0 := fun z => ρ.e.ne_zero (σ, 0) ((nondegenerate_of_det_ne_zero
    (det_ne_zero_lem_7 (R := ℂ) D.mem)).eq_zero_of_ortho fun w => (toLinearMap₂'_apply' _ _ w).symm.trans (LinearMap.congr_fun (ρ.e.ext
      (f₂ := 0) fun ⟨τ, t⟩ => by
      have := aux_eq_lem_8861 (L := D.L) (ρ.e (σ, 1)) (ρ.e (σ, 0)) (ρ.e (τ, t))
      rw [ρ.wt, ρ.wt, smul_dotProduct, mulVec_smul, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul, smul_eq_zero] at this
      rw [toLinearMap₂'_apply']
      refine this.elim (fun q => ?_) id
      obtain rfl | r := eq_or_ne σ τ
      · fin_cases t
        · norm_num at q
        · norm_num at q
        · exact z
      · simp [r] at q) w))
  have := congrArg (fun K => ρ.e (σ, 0) ⬝ᵥ K *ᵥ ρ.e (σ, 2)) (a.aux_sym_9261 e)
  simp only [← mulVec_mulVec] at this
  rw [dotProduct_mulVec _ gᵀ, vecMul_transpose, h, h', smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul] at this
  exact (mul_eq_right₀ z).1 this
theorem fin {U g g' : aux_sym_5046 D.n ℂ} {l : Fin ρ.r → ℂ} {ω : ℂ} (ev : ∀ k a, ρ.e k a ∈ V) (c : ∀ a b, V.valuation ((U - g) a b) < 1)
    (a : aux_sym_10576 D.L g) (e : g * g' = 1) (f : ∀ σ, g *ᵥ ρ.e (σ, 1) = ρ.e (σ, 1)) (h : ∀ σ, g *ᵥ ρ.e (σ, 0) = l σ • ρ.e (σ, 0))
    (w : ∀ j, V.valuation (l (ρ.J j) - ω) < 1) (aux_sym_3055 : V.valuation ω = 1)
    (o : ∀ x, (∀ a, x a ∈ V) → auxDef_8242 D x → ∀ a, V.valuation (((1 - U) *ᵥ x) a) < 1) (k b) :
    V.valuation (((U - (1 + (ω - 1) • D.pm D.y₀ + (ω⁻¹ - 1) • D.aux_sym_68 D.y₀)) *ᵥ ρ.e k) b) < 1 := by
  have q : ∀ t : ℂ, D.aux_sym_905 D.y₀ *ᵥ ρ.e k = (-Complex.I * t) • ρ.e k → (1 + (ω - 1) • D.pm D.y₀ + (ω⁻¹ - 1) • D.aux_sym_68 D.y₀) *ᵥ ρ.e k =
      (1 + (ω - 1) * (t ^ 2 + t) / 2 + (ω⁻¹ - 1) * (t ^ 2 - t) / 2) • ρ.e k := fun t s => by
    simp only [AuxStruct54.pm, AuxStruct54.aux_sym_68, add_mulVec, sub_mulVec, smul_mulVec, neg_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, s, mulVec_smul]
    match_scalars
    linear_combination (-((ω - 1) * (t ^ 2 + t) + (ω⁻¹ - 1) * (t ^ 2 - t)) / 2) * Complex.I_mul_I
  rw [sub_mulVec, q _ (aux_sym_1733 ρ k)]
  split_ifs with r
  · obtain ⟨l', s⟩ := complex_eq_lem_225 (e := ρ.e) ρ.wt a f k
    rw [← sub_add_sub_cancel _ (g *ᵥ ρ.e k), ← sub_mulVec, s, ← sub_smul]
    refine V.valuation.map_add_lt (aux_sym_8623 c (ev k) b) ((map_mul _ _ _).trans_lt
      (mul_lt_one_of_lt_of_le ?_ ((V.valuation_le_one_iff _).2 (ev k b))))
    obtain ⟨_, t⟩ := k
    obtain ⟨j, rfl⟩ := r
    have y := fun t => smul_left_injective ℂ (ρ.e.ne_zero (ρ.J j, t))
    fin_cases t
    · convert w j using 2
      rw [y _ (s.symm.trans (h _))]; simp; ring
    · rw [y _ (s.symm.trans ((f _).trans (one_smul ℂ _).symm))]; simp
    · have z := (V.valuation.map_eq_of_sub_lt (aux_sym_3055 ▸ w j)).trans aux_sym_3055
      have z' := V.valuation.ne_zero_iff.1 (z ▸ one_ne_zero)
      have h_step_48239 := V.valuation.ne_zero_iff.1 (aux_sym_3055 ▸ one_ne_zero)
      convert (show V.valuation (-(l (ρ.J j) - ω) / (l (ρ.J j) * ω)) < 1 by
        rw [map_div₀, map_mul, z, aux_sym_3055, Valuation.map_neg, mul_one, div_one]; exact w j) using 2
      rw [eq_inv_of_mul_eq_one_right (aux_sym_5243 ρ a e (h _) s)]; norm_num; field_simp
  · have := o _ (ev k) (aux_sym_130 ρ r) b
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, Valuation.map_sub_swap] at this
    simpa using this

end aux_sym_6671.aux_sym_3000.aux_sym_5412
