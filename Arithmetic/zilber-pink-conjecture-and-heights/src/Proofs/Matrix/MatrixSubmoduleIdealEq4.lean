import Proofs.MvPolynomial.MvpolyPolyPowerSeries18
import Proofs.Matrix.MatrixDetRingHomMem2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5168
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_5566
open aux_sym_7836 (AuxNs4060)
open Lie (AuxNs120)
open aux_sym_10 (AuxNs1249 aux_sym_10328)
open aux_sym_4504 (AuxNs4262 Lift aux_sym_2935)
open aux_sym_6390 (aux_sym_6695 aux_sym_7783 AuxNs420 aux_sym_7044 aux_sym_2809)
variable {n l p N : ℕ} {H : AuxNs4060 n l} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {μ : Fin l → ℤ} {σ : W →+* W}
theorem eq_of_ring_hom_lem_409 (f : O →+* R) (a : O) (M : aux_sym_5046 n O) : f.mapMatrix (a • M) = f a • f.mapMatrix M := by ext; simp
theorem eq_of_ring_hom_lem_220 (f : O →+* R) : f.mapMatrix (aux_sym_2935 p H μ O) = aux_sym_2935 p H μ R := by simp [aux_sym_2935]
theorem eq_of_ring_hom_lem_369 (f : O →+* R) (ν) : f.mapMatrix (aux_sym_2809 p H μ N ν O) = aux_sym_2809 p H μ N ν R := by simp [aux_sym_2809]
theorem aux_iff_lem_1207 {k : ℕ} {a b : aux_sym_5046 n R} : aux_sym_7783 p k a b ↔ ∃ E, a = b + (p : R) ^ k • E :=
  ⟨fun h => by
    choose E hE using fun i j => Ideal.mem_span_singleton.1 (h i j)
    exact ⟨of E, eq_add_of_sub_eq' (Matrix.ext hE)⟩,
  by rintro ⟨E, rfl⟩ i j; rw [add_sub_cancel_left]; exact Ideal.mem_span_singleton.2 ⟨_, rfl⟩⟩
theorem aux_le_lem_2038 {ν} (hμ : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) (i) :
    0 ≤ 2 * N - H.wt i ⬝ᵥ (ν + (N : ℤ) • μ) ∧ 2 * N - H.wt i ⬝ᵥ (ν + (N : ℤ) • μ) ≤ 4 * N := by
  have := abs_le.1 (hμ i); have := abs_le.1 (hν i)
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  constructor <;> nlinarith [Int.natCast_nonneg N]
variable (p H μ σ) in
def Core : Prop := ∀ (O : Type) [CommRing O] (j : W →+* O) (φ : O →+* O) N (Γ w : aux_sym_5046 n O), AuxNs4262 p O → (aux_sym_6695 p O).IsMaximal → Lift p φ →
  aux_sym_4504.aux_sym_10408 p H (aux_sym_1389 ⊤ μ) N Γ → aux_sym_7783 p (2 * N) (Γ.map φ) (w * Γ) → ∃ x ∈ AuxNs420 p H μ σ N, ∃ g, AuxNs120 H.L g ∧ Γ * aux_sym_2935 p H μ O ^ N = g * x.map j
variable (H) in
def aux_sym_5908 (c : ℕ) : Prop := ∃ 𝒟 : Finset (aux_sym_5046 n ℤ), ∀ (R : Type) [CommRing R] [IsLocalRing R], AuxNs149 c (⊤ : Subring R) → ∀ g : aux_sym_5046 _ R,
  AuxNs120 H.L g ↔ ∃! δ, δ ∈ 𝒟 ∧ ∃ k ∈ H.K (⊤ : Subring R), (c.factorial : R) • g = δ.map (Int.cast : ℤ → R) * k

theorem aux_sym_216 {V₀ : ValuationSubring ℚ} {ϖ : ℚˣ} (hϖ : ϖ.1 = p) (U : aux_sym_10328 V₀ ϖ) (ι : V₀.toSubring →+* W) (hι : ∀ a, σ (ι a) = ι a)
    (γ : AuxNs1249 H V₀.toSubring) {c₀ : ℕ} (hc : IsUnit (c₀.factorial : V₀.toSubring)) (aux_sym_1524 : aux_sym_5908 H c₀) (hμ : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1)
    (hp : p.Prime) : Core p H μ σ := by
  rintro O _ j φ N Γ w P M L ⟨h1, ⟨Γ', h2⟩, h3⟩ e
  obtain ⟨F, _, _, f, ψ, V, h_step_43885, aux_sym_4494, hψ, hV, h_step_615, aux_sym_3081, as⟩ := aux_sym_4111 P M hp L
  let c := Rat.castHom F
  obtain rfl : Units.map c ϖ = h_step_43885 := Units.ext (by rw [h_step_615, ← map_natCast c, ← hϖ]; rfl)
  have h_step_42162 := γ.map (j.comp ι)
  have δ := (h_step_42162.map f).toAuxStruct77
  have γ₀ := (γ.map V₀.toSubring.subtype).toAuxStruct77
  have p0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have aux_sym_1137 := pow_ne_zero N p0
  obtain ⟨g, eg⟩ : ∃ g, f.mapMatrix Γ = (p : F) ^ N • g := ⟨_, (smul_inv_smul₀ aux_sym_1137 _).symm⟩
  obtain ⟨g', h_step_1272⟩ : ∃ g, f.mapMatrix Γ' = (p : F) ^ N • g := ⟨_, (smul_inv_smul₀ aux_sym_1137 _).symm⟩
  have cn : ∀ {a b : aux_sym_5046 n F}, (p : F) ^ N • a = (p : F) ^ N • b → a = b := fun h => smul_right_injective _ aux_sym_1137 h
  have gg : g * g' = 1 := cn (cn (by
    have := congrArg f.mapMatrix h2
    rwa [map_mul, eg, h_step_1272, eq_of_ring_hom_lem_409, map_one, map_pow, map_natCast, smul_mul_assoc, mul_smul_comm, two_mul, pow_add, mul_smul] at this))
  have hg : AuxNs120 H.L g := ⟨.of_mul_eq_one g' gg, aux_lem_1673 fun i => cn (cn (by
    have := congrArg f.mapMatrix (h1 (Pi.single i 1))
    rwa [eq_of_ring_hom_lem_409, map_mul, map_mul, eq_of_ring_hom_lem_405, eq_of_ring_hom_lem_405, show f ∘ (Γ *ᵥ Pi.single i 1) = f.mapMatrix Γ *ᵥ Pi.single i 1 by ext; simp,
      show f ∘ Pi.single i 1 = Pi.single i 1 by ext; simp [Pi.single_apply], eg, map_pow, map_natCast, smul_mul_assoc, smul_mulVec,
      aux_sym_8511, smul_mul_assoc, mul_smul_comm] at this))⟩
  have hs : g ∈ AuxStruct242 H F (aux_sym_1389 ⊤ μ) := by
    rw [← inv_smul_smul₀ aux_sym_1137 g, ← eg]
    exact Submodule.smul_mem _ _ (aux_lem_13832 f fun a b h => not_not.1 (mt (h3 a b) h))
  obtain ⟨E, hE⟩ := aux_iff_lem_1207.1 e
  have aux_sym_8790 : ψ.mapMatrix g = f.mapMatrix (w + E * Γ') * g := cn (by
    have := congrArg f.mapMatrix hE
    rw [show f.mapMatrix (Γ.map φ) = ψ.mapMatrix (f.mapMatrix Γ) from Matrix.ext fun _ _ => (hψ _).symm, map_add, map_mul, eg, eq_of_ring_hom_lem_409,
      eq_of_ring_hom_lem_409, map_pow, map_pow, map_natCast, map_natCast] at this
    rw [this, map_add, map_mul, h_step_1272, add_mul, mul_assoc, smul_mul_assoc, mul_eq_one_comm.1 gg, smul_add, mul_smul_comm, mul_smul_comm,
      mul_one, two_mul, pow_add, mul_smul])
  have hw : f.mapMatrix (w + E * Γ') ∈ aux_sym_10424 H f := aux_mem_lem_1437 h_step_42162.toAuxStruct77 aux_sym_4494 (by
    rw [← mul_one (f.mapMatrix _), ← gg, ← mul_assoc, ← aux_sym_8790]
    exact aux_sym_2164 (aux_lem_16091 ψ hg) ⟨.of_mul_eq_one g (mul_eq_one_comm.1 gg), aux_sym_10576.aux_decl_130 hg.2 gg⟩) fun _ _ => ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := (hc.map (j.comp ι)).exists_left_inv
  have hr' := congrArg f hr
  rw [map_natCast, map_mul, map_natCast, map_one] at hr'
  obtain ⟨𝒟, aux_sym_1524⟩ := aux_sym_1524
  obtain ⟨d, -, k, hk, e1⟩ := ((aux_sym_1524 F (aux_sym_10.subring_lem (.of_mul_eq_one_right _ hr')) g).1 hg).exists
  obtain ⟨m, hm, aux_sym_7635⟩ := aux_decl_209 (M := aux_sym_43 r d) (c := c) hψ h_step_42162 γ₀ aux_sym_4494 as hV aux_sym_3081 hg (aux_sym_8422 δ.two ▸ hk) (by
    rw [eq_of_ring_hom_lem_215, aux_sym_43, smul_mul_assoc, ← e1, smul_smul, hr', one_smul]) hs hw aux_sym_8790
  obtain ⟨ν, -, k₁, hk₁, k₂, hk₂, e2⟩ := γ.aux_lem_23323 U hm
  obtain ⟨K, hK, rfl⟩ := aux_sym_10.aux_lem_1765 γ.two hk₁
  obtain ⟨K', hK', rfl⟩ := aux_sym_10.aux_lem_1765 γ.two hk₂
  have tr : ∀ K : aux_sym_5046 n V₀.toSubring, c.mapMatrix (V₀.toSubring.subtype.mapMatrix K) = f.mapMatrix ((j.comp ι).mapMatrix K) :=
    fun K => Matrix.ext fun _ _ => (aux_eq_lem_11069 _ (f.comp (j.comp ι)) _).symm
  have ia : ∀ K ∈ G H (aux_sym_1389 ⊤ μ) ⊤, f.mapMatrix ((j.comp ι).mapMatrix K) ∈ aux_sym_10424 H f := fun K a => ⟨_, aux_lem_16091 _ (γ.toAuxStruct77.aux_lem_22736 a), rfl⟩
  obtain ⟨A, hA, eA⟩ := mul_mem aux_sym_7635 (ia _ hK')
  have aux_sym_7858 := aux_sym_10.aux_eq_lem_1721 (H := H) (R := F) ν (Units.map (c : ℚ →* F) ϖ)
  nth_rw 1 [← aux_sym_10593] at aux_sym_7858
  rw [e2, map_mul, map_mul, tr, tr, mul_assoc, mul_assoc, mul_eq_one_comm] at aux_sym_7858
  have aux_sym_755 : g = f.mapMatrix A * (H.aux_sym_9569 (-ν) (Units.map c ϖ) * f.mapMatrix ((j.comp ι).mapMatrix K)) := by
    rw [eA]; simp only [mul_assoc] at aux_sym_7858 ⊢; rw [aux_sym_7858, mul_one]
  have aux_sym_8407 : ∀ i, H.wt i ⬝ᵥ ν ≤ N := fun i => by
    obtain ⟨_, ⟨A', -, rfl⟩, -, a1⟩ := aux_eq_lem_11746 (f := f) ⟨A, hA, rfl⟩
    obtain ⟨_, ⟨B, -, rfl⟩, a2, -⟩ := aux_eq_lem_11746 (ia _ hK)
    have : f.mapMatrix (A' * Γ * B) = (p : F) ^ N • H.aux_sym_9569 (-ν) (Units.map c ϖ) := by
      rw [map_mul, map_mul, eg, aux_sym_755, mul_smul_comm, ← mul_assoc, a1, one_mul, smul_mul_assoc, mul_assoc, a2, mul_one]
    have := (aux_sym_10.aux_iff_lem_1909 (A := V.toSubring) (ϖ := Units.map c ϖ) (r := N + H.wt i ⬝ᵥ -ν) (h_step_615 ▸ natCast_mem _ p) fun h => by
      obtain ⟨b, hb⟩ := (hV _).1 h
      exact aux_sym_344 M (.of_mul_eq_one b (aux_sym_4494 (by rw [map_mul, hb, map_natCast, ← h_step_615, map_one, Units.mul_inv])))).1
        ((hV _).2 ⟨_, (congrFun (congrFun this i) i).trans (by
          rw [Matrix.smul_apply, AuxNs4060.aux_sym_9569, diagonal_apply_eq, _root_.zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, h_step_615,
            smul_eq_mul])⟩)
    rw [dotProduct_neg] at this; omega
  have aux_sym_6691 : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N := fun i => abs_le.2 ⟨by
    obtain ⟨j, hj⟩ := aux_sym_10.aux_sym_2786 γ.aux_sym_8325 i
    have := aux_sym_8407 j
    rw [aux_sym_10.aux_eq_lem_16109 hj] at this; omega, aux_sym_8407 i⟩
  refine ⟨_, ⟨ν, ι.mapMatrix K, ⟨aux_sym_6413 ι γ.two hK, Matrix.ext fun _ _ => hι _⟩, aux_sym_6691, rfl⟩, A, hA, aux_sym_3 aux_sym_4494 ?_⟩
  have aux_sym_4684 : (p : F) ^ N • (H.aux_sym_9569 (-ν) (Units.map c ϖ) * diagonal fun i => ((p : F) ^ (1 - H.wt i ⬝ᵥ μ).toNat) ^ N) = aux_sym_2809 p H μ N ν F := by
    rw [AuxNs4060.aux_sym_9569, diagonal_mul_diagonal, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    have := abs_le.1 (hμ i)
    rw [Pi.smul_apply, smul_eq_mul, Units.val_zpow_eq_zpow_val, h_step_615, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ p0, ← zpow_add₀ p0, Nat.cast_mul, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (aux_le_lem_2038 hμ aux_sym_6691 i).1,
      dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul]
    congr 1; ring
  rw [← RingHom.mapMatrix_apply, map_mul, map_mul, map_mul, map_mul, eq_of_ring_hom_lem_369, eq_of_ring_hom_lem_369, map_pow, eq_of_ring_hom_lem_220, ← aux_sym_4684, eg, aux_sym_755, aux_sym_2935, diagonal_pow,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_assoc, mul_assoc]
  exact congrArg (fun x => _ • (_ * (_ * x))) (aux_eq_lem_4324 (aux_lem_13832 f (aux_lem_13832 _ (aux_sym_10.aux_mem_lem_1235 hK))) fun z => ((p : F) ^ (1 - z).toNat) ^ N)

theorem aux_sym_4392 (aux_sym_7314 : aux_sym_4504.auxDef_6781) (s : aux_sym_4504.AuxStruct242) (c₁ : ℕ) : ∃ c, 0 < c ∧ ∀ p (e : aux_sym_4504.Loc p), e.toAuxStruct242 = s → c < p → c₁ < p ∧ p.Prime ∧ AuxNs4262 p e.W ∧
    (aux_sym_6695 p e.W).IsMaximal ∧ Lift p e.ringHomDef_149 ∧ (∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1) ∧ Core p e.H e.μ e.ringHomDef_149 ∧ ∃ c₀, aux_sym_5908 e.H c₀ ∧
    ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → aux_sym_8465 e.H R ∧ AuxNs1249 e.H R ∧ IsUnit (c₀.factorial : R) := by
  obtain ⟨a, a0, ha⟩ := s.hH.1.aux_sym_9587
  obtain ⟨b, -, hb⟩ := aux_lem_11768 _ _ s.H s.hH.1
  refine ⟨a + b + c₁, by omega, ?_⟩
  rintro p e rfl h
  have hp := e.v.hp.1
  obtain ⟨d, P, -, L, -⟩ := aux_sym_7314.2 p e
  have aux_sym_1524 : aux_sym_5908 e.H b := (hb ⊤).imp fun _ x => x.2
  have q : ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → aux_sym_8465 e.H R ∧ AuxNs1249 e.H R ∧ IsUnit (b.factorial : R) :=
    fun R _ _ u => and_assoc.1 ⟨ha a le_rfl R (of_prime_lem_152 hp u (by omega)), of_prime_lem_152 hp u (by omega)⟩
  have M : (aux_sym_6695 p e.W).IsMaximal := by
    obtain ⟨-, x, y⟩ := d
    rw [show (⟨e.ϖ.1, x⟩ : e.W) = p from Subtype.ext e.hϖ] at y
    rw [aux_sym_6695, ← y]
    exact IsLocalRing.maximalIdeal.isMaximal e.W
  have hμ : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega
  have U := aux_sym_10.aux_sym_1959 d
  let c := Rat.castHom e.K
  let ϖ : ℚˣ := .mk0 p (Nat.cast_ne_zero.2 hp.ne_zero)
  have e1 : Units.map c ϖ = e.ϖ := Units.ext ((map_natCast c p).trans e.hϖ.symm)
  let ι : (e.W.comap c).toSubring →+* e.W := (c.comp (Subring.subtype _)).codRestrict e.W fun a => a.2
  have : IsLocalRing (e.W.comap c).toSubring := inferInstanceAs (IsLocalRing (e.W.comap c))
  have aux_sym_1323 := q (e.W.comap c).toSubring fun u => aux_sym_344 M (map_natCast ι p ▸ u.map ι)
  refine ⟨by omega, hp, P, M, L, hμ, aux_sym_216 (ϖ := ϖ) rfl ⟨natCast_mem _ p, fun r => ?_, fun x => ?_⟩ ι
    (fun x => Subtype.ext (map_ratCast e.σ x.1)) aux_sym_1323.2.1 aux_sym_1323.2.2 aux_sym_1524 hμ hp, b, aux_sym_1524, q⟩
  · rw [← U.pow r, ← e1, ← map_zpow]; rfl
  · obtain ⟨r, ε, h1, h2⟩ := U.fac (Units.map c x)
    rw [← e1, ← map_zpow, ← inv_mul_eq_iff_eq_mul, ← map_inv, ← map_mul] at h2
    exact ⟨r, (ϖ ^ r)⁻¹ * x, by subst h2; exact h1, (mul_inv_cancel_left _ _).symm⟩
end aux_sym_6671.AuxNs5168
