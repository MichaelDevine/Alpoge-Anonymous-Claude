import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation6

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open NumberField Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 AuxNs4790
open aux_sym_4157 (aux_sym_8097)

namespace AuxNs2958

theorem aux_lem_7501 {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R} (h : e ≤ e')
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem aux_sym_7553 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem aux_le_lem_131 (L : ℕ) : L ≤ size L :=
  (Nat.lt_two_pow_self (n := L)).le.trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self (n := L)).le)

theorem aux_lem_519 {K ι : Type} [Field K] [CharZero K] {τ : ι → K}
    (hτ : AlgebraicIndependent ℚ τ) (h : ∀ f, ∃ g, aux_sym_9536 g τ f) :
    IsTranscendenceBasis ℚ τ := by
  refine hτ.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun f => ?_⟩
  obtain ⟨g, H, hH, -, hz⟩ := h f
  by_contra hf
  have hi := (hτ.option_iff_transcendental f).2 hf
  have h0 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hi (by rw [MvPolynomial.aeval_map_algebraMap, hz, map_zero])
  exact hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
    (by rw [h0, map_zero]))

theorem aux_le_lem_110 {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k} {q s : ℕ}
    (𝒜 : V.AuxStruct20 q s) : V.dim ≤ s := by
  simpa using Fintype.card_le_of_injective 𝒜.base (𝒜.independent.injective.of_comp)

theorem aux_lem_4301 {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k} {q s : ℕ}
    (𝒜 : V.AuxStruct20 q s) {x : V.X} {i : Fin (q + 1)} (hx : x ∈ (𝒜.U i).1) (j : Fin s) :
    AuxNs1037 x (𝒜.t i j) :=
  (𝒜.aux_sym_9165 i (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hx

theorem aux_lem_20107 (m : ℕ) : ∀ k : ℕ, m.factorial ^ k ∣ (k * m).factorial
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (Nat.mul_dvd_mul_right (aux_lem_20107 m k) _).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem aux_lem_18230 {S M : ℕ} (h : S * 2 ^ S ≤ M) :
    ((aux_sym_7170 1 S : ℕ+) : ℕ) ∣ ((aux_decl_18 M : ℕ+) : ℕ) := by
  rw [aux_sym_7170, PNat.pow_coe, PNat.mul_coe, PNat.one_coe, one_mul]
  exact (aux_lem_20107 _ S).trans (Nat.factorial_dvd_factorial h)

theorem aux_le_lem_6726 (hL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F)
    {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨c, hc⟩ := h
  have hc₀ : 0 < c := Nat.pos_of_ne_zero fun h₀ => N'.ne_zero (by rw [hc, h₀, mul_zero])
  have hN : N' = N * ⟨c, hc₀⟩ := PNat.eq hc
  obtain ⟨h₁, h₂, -⟩ := (hL F).2.1 w N ⟨c, hc₀⟩
  obtain ⟨h₃, -⟩ := (hL F).2.1 w ⟨c, hc₀⟩ 1
  rw [hN, h₂]
  exact le_mul_of_one_le_right (zero_le_one.trans h₁) h₃

theorem aux_le_lem_1353 {y : ℕ} (hy : 2 ≤ y) : y + 2 ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [pow_succ]; omega

theorem aux_le_lem_5812 (g : ℕ) :
    g + 1 + aux_sym_4185 (g + 1) 5 + 1 ≤ 2 ^ 2 ^ (10 ^ 16 * (g + 1) ^ 5) := by
  have hc : aux_sym_4185 (g + 1) 5 = 10 ^ 15 * (g + 2) ^ 5 := by simp only [aux_sym_4185]; ring
  have h₁ : (g + 2) ^ 5 ≤ 32 * (g + 1) ^ 5 :=
    calc (g + 2) ^ 5 ≤ (2 * (g + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      _ = 32 * (g + 1) ^ 5 := by ring
  have h₂ : g + 1 ≤ (g + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  set y := 10 ^ 16 * (g + 1) ^ 5 with hy
  have h₃ : g + 1 + aux_sym_4185 (g + 1) 5 + 1 ≤ 4 * y := by
    rw [hc, hy]; nlinarith
  have h₄ : 2 ≤ y := by
    rw [hy]; nlinarith
  have h₅ : 4 * y < 2 ^ (y + 2) :=
    calc 4 * y < 4 * 2 ^ y := by have := Nat.lt_two_pow_self (n := y); omega
      _ = 2 ^ (y + 2) := by rw [pow_add]; norm_num [mul_comm]
  exact h₃.trans (h₅.le.trans (Nat.pow_le_pow_right (by norm_num) (aux_le_lem_1353 h₄)))

theorem aux_le_lem_7843 (g : ℕ) :
    size (g + 1 + aux_sym_4185 (g + 1) 5) * 2 ^ size (g + 1 + aux_sym_4185 (g + 1) 5) ≤ auxDef_5271 g := by
  set m := g + 1 + aux_sym_4185 (g + 1) 5
  have hm := aux_le_lem_5812 g
  have h₁ : size m * 2 ^ size m ≤ 2 ^ (2 * size m) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := size m)).le
  have h₂ : 2 * size m ≤ 2 ^ 2 ^ (m + 1) := by
    have h := Nat.one_le_two_pow (n := m)
    calc 2 * size m = 2 ^ (2 ^ m + 1) := by rw [size, pow_succ']
      _ ≤ 2 ^ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by rw [pow_succ]; omega)
  have h₃ : size m * 2 ^ size m ≤ 2 ^ 2 ^ 2 ^ (m + 1) :=
    h₁.trans (Nat.pow_le_pow_right (by norm_num) h₂)
  refine h₃.trans ?_
  change _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ 2 ^ (10 ^ 16 * (g + 1) ^ 5)
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num)
    (Nat.pow_le_pow_right (by norm_num) hm))

end AuxNs2958

open AuxNs2958 in
theorem aux_sym_8457 : AuxNs2958 := by
  intro hL hD hP hA hB g k _ _ V q s 𝒜 hsize F _ _ _ P h_step_36880
  obtain ⟨z, h_step_7754, h_step_19002, hloc, h_step_43002⟩ := hP k V F P
  obtain ⟨hτ, aux_sym_1508, aux_sym_2511⟩ := hD k V 𝒜.τ 𝒜.independent
  have hreg : ∀ i j, 𝒜.t i j ∈ z.A := fun i j => (h_step_19002 _).2 (aux_lem_4301 𝒜 (h_step_36880 i) j)
  let 𝒢 : Germ F :=
    { K := V.K
      s := V.dim
      T := 𝒜.τ
      basis := aux_lem_519 𝒜.independent hτ
      D := fun i => aux_sym_1508 i
      dual := fun i j => by
        rw [aux_sym_2511]
        rcases eq_or_ne i j with rfl | h
        · simp
        · simp [h, h.symm]
      z := z
      isLocal := hloc
      aux_sym_4111 := h_step_43002
      mem := fun i => hreg 0 (𝒜.base i) }
  have hdim : V.dim ≤ s := aux_le_lem_110 𝒜
  have hqs : q + s ≤ g := hsize.1
  have hS := aux_le_lem_7843 g
  have aux_sym_2965 : size (g + 1 + aux_sym_4185 (g + 1) 5) ≤ auxDef_5271 g :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans hS
  by_cases hR : 𝒢.AuxNs1374 (g + 1) 2 (g + 1) 1
  · right
    intro w i h_step_6270 j
    have h_step_39017 : ∀ i j, 𝒢.aux_sym_8954 2 (g + 1) (𝒜.t i j) := fun i j => by
      obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hsize.2 i j
      have hg : g ≤ size (g + 1) := (Nat.le_succ g).trans (aux_le_lem_131 _)
      exact ⟨hreg i j, H, hH,
        ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩
    obtain ⟨i₀, hi₀⟩ := hB F 𝒢 (g + 1) (g + 1) (q + 1) s 𝒜.t hR (by omega)
      (fun i j => ⟨𝒜.ne_zero i j, h_step_39017 i j⟩) (hA k V q s 𝒜 aux_sym_1508 aux_sym_2511).1 w
    have hB₁ : 1 ≤ w.bound (aux_sym_7170 1 (size (g + 1 + aux_sym_4185 (g + 1) 5))) := ((hL F).2.1 w _ 1).1
    refine (h_step_6270.2 i₀ (h_step_36880 i₀) _ hB₁ (fun j => ?_) j).trans
      (aux_le_lem_6726 hL w (aux_lem_18230 hS))
    rw [← h_step_7754]
    exact hi₀ j
  · left
    have hex : ∃ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 ∧
        aux_sym_10678.AuxNs6472.aux_sym_270 2 (size (g + 1 + aux_sym_4185 (g + 1) 1)) H ∧
          MvPolynomial.aeval (z.val ∘ 𝒜.τ) H = 0 := by
      by_contra aux_sym_8036
      push Not at aux_sym_8036
      exact hR ⟨show V.dim ≤ g + 1 by omega, le_rfl, le_rfl, fun H h₀ hs => aux_sym_8036 H h₀ hs⟩
    obtain ⟨H, h₀, ⟨hd, hc⟩, hz⟩ := hex
    have hle : size (g + 1 + aux_sym_4185 (g + 1) 1) ≤ auxDef_5271 g :=
      (aux_sym_7553 (by
        have : aux_sym_4185 (g + 1) 1 ≤ aux_sym_4185 (g + 1) 5 := by
          unfold aux_sym_4185; exact Nat.pow_le_pow_right (by omega) (by norm_num)
        omega)).trans aux_sym_2965
    refine aux_lem_7501 hle ⟨H, h₀, ⟨hd, hc⟩, ?_⟩
    rw [← h_step_7754]
    exact hz

end aux_sym_5167.V.AuxNs1303
