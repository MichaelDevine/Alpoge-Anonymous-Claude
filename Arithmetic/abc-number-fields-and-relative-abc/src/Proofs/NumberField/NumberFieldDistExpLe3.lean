import Proofs.General.AuxLemmas1399
import Proofs.General.CardLe14
import Proofs.General.AuxLemmas511

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 aux_sym_7135 AuxNs163)

namespace AuxNs182
variable {A : AuxStruct6} {n : ℕ} {L : aux_sym_1884 A n}

private theorem aux_le_lem_361 (h : L.AuxNs220) : 2 ≤ L.ρ := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.aux_sym_9825.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h_step_256 : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  exact_mod_cast h_step_256.trans hρ

private theorem aux_le_lem_5762 (h : L.AuxNs220) : 2 ≤ L.ε / 10 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.aux_sym_9825.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h5 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  have h_step_24191 : (20 : ℝ) ≤ (L.U : ℝ) ^ 25 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have key : 20 * (L.U : ℝ) ^ 5 ≤ L.S.lam := by
    calc 20 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 := by gcongr
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := hl
  rw [aux_sym_1884.ε, div_div, le_div_iff₀ (by positivity)]
  linarith

private theorem aux_le_lem_1391 (h : L.AuxNs220) {G : ℝ} (hG : G ≤ n * L.S.κ * (L.U : ℝ) ^ 2) :
    2 * G / ((L.ρ - 1 : ℕ) : ℝ) ≤ L.ε / 100 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.aux_sym_9825.1
  have hn : (n : ℝ) ≤ L.U / 10 := by
    have : ((10 * n : ℕ) : ℝ) ≤ L.U := by exact_mod_cast h.aux_sym_9825.2.2
    push_cast at this
    linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := h.lam.2.2
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h_step_21294 : (0 : ℝ) < L.S.lam := lt_of_lt_of_le (by positivity) hl
  have two := aux_le_lem_361 h
  have hc : ((L.ρ - 1 : ℕ) : ℝ) = (L.ρ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  have h_step_256 : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have cpos : (0 : ℝ) < ((L.ρ - 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ L.ρ := by exact_mod_cast two
    rw [hc]; linarith
  have aux_sym_8595 : (L.U : ℝ) ^ 9 * L.S.lam / 2 ≤ ((L.ρ - 1 : ℕ) : ℝ) := by rw [hc]; linarith
  have h_step_45198 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  rw [div_le_iff₀ cpos]
  calc 2 * G ≤ 2 * ((L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) * (L.U : ℝ) ^ 2) := by
        have := L.S.fld_2906
        have : (n : ℝ) * L.S.κ ≤ (L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) :=
          mul_le_mul hn hκ this (by positivity)
        nlinarith [sq_nonneg (L.U : ℝ)]
    _ = 2 / 25 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 3 := by ring
    _ ≤ (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 4 / 200 := by
        have : 2 / 25 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 4 / 200 := by
          have : 0 ≤ (L.U : ℝ) ^ 3 := by positivity
          nlinarith
        nlinarith [sq_nonneg (L.S.lam : ℝ)]
    _ = L.ε / 100 * ((L.U : ℝ) ^ 9 * L.S.lam / 2) := by
        rw [aux_sym_1884.ε]; field_simp; ring
    _ ≤ L.ε / 100 * ((L.ρ - 1 : ℕ) : ℝ) := by
        have : 0 ≤ L.ε / 100 := by rw [aux_sym_1884.ε]; positivity
        gcongr
end AuxNs182

open AuxNs182 in
theorem aux_lem_20882 : auxDef_2520 := by
  intro h_step_49001 h_step_28269 h_step_39162 h_step_21929 A n L h 𝒜 σ _ _ _ _ 𝒜' _ _ Z Z' φ w w' a y g k D e m hk aux_sym_10730 hD
    rep aux_sym_425 loc off aux_sym_5285 card sum
  set c : ℝ≥0 := ((L.ρ - 1 : ℕ) : ℝ≥0) with h_step_47321
  have two := aux_le_lem_361 h
  have cpos : 0 < c := by rw [h_step_47321]; exact_mod_cast (by omega : 0 < L.ρ - 1)
  have f1 : A.AuxNs1526 (k⁻¹ • y) := aux_sym_10730.smul k⁻¹
  obtain ⟨y₃, f₃, h_step_31615, D₃, d₃⟩ :=
    A.dist_le_of_nnreal_lem_53 (f1.aux_decl_133 c) (aux_sym_6440.of_nnreal_lem_371 (k⁻¹ • y) c) 1
  have aux_sym_5829 : aux_sym_10033.AuxNs2652 y₃ L.ρ := by
    have e1 : ⌈((1 : ℝ≥0) : ℝ) * (c : ℝ)⌉₊ + 1 = L.ρ := by
      rw [NNReal.coe_one, one_mul, h_step_47321, NNReal.coe_natCast, Nat.ceil_natCast]
      omega
    rwa [e1] at h_step_31615
  have hD1 : A.D (k⁻¹ • y) ≤ D := by
    have e1 := A.aux_sym_2338 k⁻¹ 0 y
    rw [aux_sym_6440.aux_eq_lem_6083] at e1
    rw [e1, NNReal.coe_inv]
    calc (k : ℝ)⁻¹ * A.D y ≤ (k : ℝ)⁻¹ * (k * D) := by gcongr
      _ = D := by field_simp
  refine ⟨g • y₃, ⟨f₃.aux_sym_192 g, AuxNs2793.aux_lem_1490 aux_sym_5829 g, ?_⟩, ?_⟩
  · change A.D (A.toAuxStruct53.aux_sym_192 g y₃) ≤ D
    rw [A.aux_eq_lem_5493 g f₃]
    calc A.D y₃ ≤ (1 : ℝ≥0) * A.D ((k⁻¹ • y).aux_decl_133 c) := D₃
      _ ≤ A.D (k⁻¹ • y) := by rw [NNReal.coe_one, one_mul]; exact A.le_of_nnreal_lem_203 f1 c
      _ ≤ D := hD1
  refine (h_step_49001 L.S).mono rep le_rfl fun P hP hR => ?_
  have hπ : 0 < L.π := h.aux_sym_10912.1
  have hπ' : L.π ≤ 1 / 1000 := h.aux_sym_10912.2.1
  have m1 := (h_step_21929 L.S P Z w (k • a) y (k * e) (90 * L.π) hP hR).smul k⁻¹
  rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at m1
  have aux_sym_6527 : ((k⁻¹ : ℝ≥0) : ℝ) * (k * e) = e := by
    rw [NNReal.coe_inv]; field_simp
  rw [aux_sym_6527] at m1
  have aux_sym_1252 : L.S.AuxNs4076 P Z w a y₃ (e + L.ε / 100 + 2) (90 * L.π) := by
    refine ⟨m1.1, fun E hE => ?_⟩
    have pl := h_step_39162 L.S P w E hP m1.1 hE.1
    have aux_sym_10533 : 0 ≤ aux_sym_1573 L.S a 0 := Real.sqrt_nonneg _
    have h_step_13380 : aux_sym_1573 L.S a 0 ^ 2 ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by
      have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
      have aux_sym_2375 : 0 ≤ (n : ℝ) * L.S.κ := mul_nonneg n.cast_nonneg L.S.fld_2906
      calc aux_sym_1573 L.S a 0 ^ 2 ≤ (√(n * L.S.κ) * ∑ x, (a x : ℝ)) ^ 2 :=
            pow_le_pow_left₀ aux_sym_10533 (h_step_28269 L.S a 0).2.1 2
        _ = n * L.S.κ * (∑ x, (a x : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt aux_sym_2375]
        _ ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by gcongr
    have h_step_28838 : dist ((L.S.aux_sym_283 w a P E).aux_decl_133 c) (L.S.aux_sym_283 w a P E) ≤ L.ε / 100 := by
      refine (pl.clip a c cpos).trans ?_
      have := aux_le_lem_1391 h h_step_13380
      rwa [h_step_47321, NNReal.coe_natCast]
    have d1 : dist (A.auxDef_6224 P y₃) (A.auxDef_6224 P ((k⁻¹ • y).aux_decl_133 c)) ≤ 2 := by
      refine ((A.aux_lem_20003 P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      simpa only [one_smul] using d₃
    have d2 : dist (A.auxDef_6224 P ((k⁻¹ • y).aux_decl_133 c)) ((L.S.aux_sym_283 w a P E).aux_decl_133 c) ≤ e := by
      rw [A.eq_of_nnreal_lem_417]
      refine ((aux_sym_6440.of_nnreal_lem_366 c).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact m1.2 E hE
    linarith [dist_triangle (A.auxDef_6224 P y₃) (A.auxDef_6224 P ((k⁻¹ • y).aux_decl_133 c)) (L.S.aux_sym_283 w a P E),
      dist_triangle (A.auxDef_6224 P ((k⁻¹ • y).aux_decl_133 c)) ((L.S.aux_sym_283 w a P E).aux_decl_133 c) (L.S.aux_sym_283 w a P E)]
  have aux_sym_8663 := (h_step_21929 L.S P Z w a y₃ _ _ hP aux_sym_1252).aux_sym_3679 y₃ _ L.π (by rw [dist_self, zero_add])
    (by linarith)
  obtain ⟨E, hE⟩ := aux_sym_425 P hP
  have aux_sym_1726 := (h_step_21929 L.S P Z w a y₃ _ _ hP aux_sym_8663).reset Z' φ w' g L.π (100 * L.π) loc ⟨E, hE⟩ off
    aux_sym_5285 (by linarith)
  have h_step_29838 : 0 ≤ L.S.aux_sym_2300 (L.π + L.π + 100 * L.π) := by
    unfold AuxNs218.aux_sym_2300; positivity
  have h_step_54761 := h.aux_sym_10912.2.2.2.2.2 (L.π + L.π + 100 * L.π) (by linarith) (by linarith)
  have h_step_38185 : (Fintype.card 𝒜' : ℝ) ≤ L.N := by exact_mod_cast card
  have step : (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * L.S.aux_sym_2300 (L.π + L.π + 100 * L.π) ≤
      L.U * L.N * L.S.aux_sym_2300 (L.π + L.π + 100 * L.π) := by
    have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
    gcongr
  have e2 := aux_le_lem_5762 h
  refine (h_step_21929 L.S P Z' w' a (g • y₃) _ _ hP aux_sym_1726).aux_sym_3679 (g • y₃) (e + L.ε / 2) _
    (by rw [dist_self, zero_add]; linarith) le_rfl

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

namespace AuxNs5493

variable {A : AuxStruct6} {n : ℕ}

theorem aux_le_lem_4394 (L : aux_sym_1884 A n) : 0 ≤ L.ε := by
  unfold aux_sym_1884.ε
  positivity

theorem aux_sym_3746 {L : aux_sym_1884 A n} (hL : L.AuxNs220) : 0 ≤ L.h := by
  have aux_sym_5952 : 0 ≤ L.J := by
    have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg L.U).trans hL.size.2.2.2
    have hH : (0 : ℝ) ≤ L.H := zero_le_one.trans hL.size.2.2.1
    exact (mul_nonneg (by positivity) (add_nonneg hH hx)).trans hL.size.1
  unfold aux_sym_1884.h
  positivity

theorem aux_le_lem_9047 {L : aux_sym_1884 A n} (hL : L.AuxNs220) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.aux_sym_5341.2.2.1

theorem of_nnreal_lem_241 (S : AuxNs218 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → auxDef_263} {w : σ → 𝒜 → A.AuxStruct4} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.AuxNs5071 Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.AuxNs5071 Z w a y e' p' m' := by
  unfold AuxNs218.AuxNs5071 AuxNs218.AuxNs6603 AuxNs218.AuxNs4076 at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.aux_sym_10455)),
    fun P hP h_step_55255 => ⟨(hq P hP h_step_55255).1, fun E hE => ((hq P hP h_step_55255).2 E ?_).trans he⟩⟩
  unfold zmodDef_125 at *
  exact ⟨hE.1, hE.2.trans hp⟩

theorem mono {L : aux_sym_1884 A n} (hL : L.AuxNs220) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.AuxStruct4} {a : σ × Fin n → ℝ≥0} {D D' : ℝ} {c c' : ℕ}
    (h : L.Lift z w a D c) (hD : D + c * L.h ≤ D' + c' * L.h) (hc : c ≤ c') :
    L.Lift z w a D' c' := by
  intro Z aux_sym_5944
  obtain ⟨y, ⟨aux_sym_10730, h_step_42991, aux_sym_8322⟩, hr⟩ := h Z aux_sym_5944
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨y, ⟨aux_sym_10730, h_step_42991, aux_sym_8322.trans hD⟩, of_nnreal_lem_241 _ hr (mul_le_mul_of_nonneg_right hc' (aux_le_lem_4394 L))
    le_rfl (mul_le_mul_of_nonneg_right hc' (aux_le_lem_9047 hL))⟩

theorem aux_sym_256 (hp : AuxNs2398) (L : aux_sym_1884 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.AuxStruct4) (hw : ∀ P, AuxNs6901 P w) :
    L.Lift z w 0 0 0 := by
  classical
  intro Z _
  refine ⟨0, ⟨AuxStruct6.AuxNs1526.aux_sym_256, aux_sym_10033.AuxNs2652.mono aux_sym_1256.AuxNs6519.aux_lem_8914 (Nat.zero_le _),
    by simp [A.aux_lem_13119]⟩, ?_⟩
  unfold AuxNs218.AuxNs5071 AuxNs218.AuxNs6603 AuxNs218.AuxNs4076
  refine ⟨∅, by simp, fun P hP _ => ⟨hw P, fun E hE => ?_⟩⟩
  have aux_sym_2202 := ((hp L.S P w E hP (hw P) hE.1).metric 0 0).2.1
  have h0 : aux_sym_1573 L.S (0 : σ × Fin n → ℝ≥0) 0 = 0 := by simp [aux_sym_1573, aux_decl_973]
  rw [h0, aux_iff_lem_479] at aux_sym_2202
  have h_step_23599 : A.auxDef_6224 P 0 = 0 := aux_iff_lem_479.1 (by rw [AuxStruct6.aux_eq_lem_7953]; exact aux_iff_lem_479.2 rfl)
  rw [aux_sym_2202, h_step_23599, dist_self]
  simp

theorem aux_sym_6674 (hp : AuxNs2398) {L : aux_sym_1884 A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.AuxStruct4} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {τ : Type} [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ha : ∀ q, q.1 ∉ Set.range f → a q = 0) :
    L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c := by
  classical
  intro Z aux_sym_5944
  obtain ⟨y, hy, hr⟩ := h Z aux_sym_5944
  refine ⟨y, hy, ?_⟩
  unfold AuxNs218.AuxNs5071 AuxNs218.AuxNs6603 AuxNs218.AuxNs4076 at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP h_step_55255 => ⟨(hq P hP h_step_55255).1.comp f hf, fun E hE => ?_⟩⟩
  rw [← ((hp L.S P w E hP (hq P hP h_step_55255).1 hE.1).sub f a _ hf (fun _ _ => rfl) ha).2]
  exact (hq P hP h_step_55255).2 E hE

theorem aux_decl_459 (hm : nnrealDef_185) {L : aux_sym_1884 A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.AuxStruct4} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜')
    (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.AuxStruct4) (hf : Function.Injective f) (hz : z' ∘ f = z)
    (hw : ∀ α v, aux_sym_198 w' α v = aux_sym_198 w α (v ∘ f)) : L.Lift z' w' a D c := by
  classical
  intro Z' hZ'
  have aux_sym_5944 : AuxNs6477 (Z' ∘ f) z 0 := by
    have := aux_sym_5167.E.aux_lem_24737.1 Z' z' 0 hZ' ⟨f, hf⟩
    rwa [show ((⟨f, hf⟩ : 𝒜 ↪ 𝒜') : 𝒜 → 𝒜') = f from rfl, hz] at this
  obtain ⟨y, hy, hr⟩ := h _ aux_sym_5944
  refine ⟨y, hy, ?_⟩
  unfold AuxNs218.AuxNs5071 AuxNs218.AuxNs6603 at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP h_step_55255 => ?_⟩
  have off : aux_sym_10349 (auxDef_1178 1 (Z' ∘ f)) (aux_sym_387 (fun v => v ∘ f) Z') 0 := by
    change aux_sym_1256.aux_sym_297 (fun ω => ∃ α, Z' (f α) ω ≠ Z' (f α) ω) ≤ 0
    simp [aux_sym_1256.aux_sym_297]
  have aux_sym_5285 : aux_sym_7624 (fun v : 𝒜' → ℤ => v ∘ f) w w' :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf.extend_apply u 0 α⟩⟩, hw⟩
  simpa using (hm L.S P _ w a y _ _ hP (hq P hP h_step_55255)).carry Z' _ w' 1 0 (fun α => aux_sym_5944.1 α) off aux_sym_5285

theorem aux_lem_485 (hf : AuxNs182) (hb : AuxNs6484) {L : aux_sym_1884 A n} (hL : L.AuxNs220) (z : ℝ)
    (hz : L.x ≤ z) (hB : L.Base z) (j : Fin n) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) 0 1 := by
  intro Z aux_sym_5944
  obtain ⟨y, R, ⟨aux_sym_10730, -, hy⟩, hr⟩ := hB j Z aux_sym_5944
  have hπ : 0 < L.π := hL.aux_sym_10912.1
  have aux_sym_9871 : L.S.AuxStruct302 Z L.π := by
    have h2 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by
      have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.aux_sym_9825.1
      have h3 : (1 : ℝ) ≤ L.N := by exact_mod_cast hL.aux_sym_10912.2.2.2.2.1
      have h4 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    have hle : 2 * (Fintype.card Unit : ℝ) * Real.exp (n * L.S.aux_sym_8911 - L.x) ≤ L.π := by
      rw [Fintype.card_unit, Nat.cast_one, mul_one]
      exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.aux_sym_10912.2.2.1
    intro P hP
    obtain ⟨E, hE⟩ := (hb Z (fun _ => z) L.x aux_sym_5944).1 L.S (fun _ => hz) P hP
    unfold zmodDef_125 at *
    exact ⟨E, hE.1, hE.2.trans hle⟩
  have hrep : L.S.AuxNs5071 Z (fun _ _ : Unit => 1) ((1 : ℝ≥0) • Pi.single ((), j) 1) y
      ((1 : ℝ≥0) * (L.ε / 2)) (90 * L.π) (L.μ₁ / 2) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact of_nnreal_lem_241 _ hr le_rfl (by linarith) le_rfl
  have hD : A.D y ≤ (1 : ℝ≥0) * (0 + ((1 : ℕ) : ℝ) * L.h) := by
    simp only [NNReal.coe_one, Nat.cast_one, one_mul, zero_add]
    linarith [aux_sym_3746 hL]
  have off : aux_sym_10349 (auxDef_1178 1 (aux_sym_387 id Z)) Z L.π := by
    change aux_sym_1256.aux_sym_297 (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ L.π
    simpa [aux_sym_1256.aux_sym_297] using hπ.le
  have hsum : ∑ q, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q : ℝ) ≤ L.U := by
    have h1 : ∑ q, (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q = 1 := by simp
    rw [← NNReal.coe_sum, h1, NNReal.coe_one]
    exact_mod_cast (by have := hL.aux_sym_9825.1; omega : 1 ≤ L.U)
  obtain ⟨y', hy', hr'⟩ := hf L hL Z Z id _ _ _ y 1 1 _ _ _ one_pos aux_sym_10730 hD hrep aux_sym_9871
    (fun α => aux_sym_5944.1 α) off ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    (by simpa using hL.aux_sym_10912.2.2.2.2.1) hsum
  refine ⟨y', hy', of_nnreal_lem_241 _ hr' ?_ le_rfl ?_⟩
  · simp only [Nat.cast_one, one_mul]
    linarith
  · simp only [Nat.cast_one, one_mul]
    linarith [aux_le_lem_9047 hL]

end AuxNs5493

theorem aux_lem_31584 : auxDef_7622 := by
  intro _ hp hm hb hf A n L hL
  exact ⟨fun z hz hB j => AuxNs5493.aux_lem_485 hf hb hL z hz hB j, fun z w =>
    ⟨AuxNs5493.aux_sym_256 hp L z w, fun _ _ _ h =>
      ⟨fun _ _ hD hc => AuxNs5493.mono hL h hD hc, fun f hf ha => AuxNs5493.aux_sym_6674 hp h f hf ha,
        fun f z' w' hf hz hw => AuxNs5493.aux_decl_459 hm h f z' w' hf hz hw⟩⟩⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028

variable {n : ℕ} {σ : Type}

private theorem sum_lt_lem_14 {M : Type} [AddCommMonoid M] {k : ℕ} (hk : k ≤ n) (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = k then f i else 0) = if 0 < k then f (k - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin n)
      (fun i _ hi => ite_eq_right fun e => hi (Fin.ext (by simp; omega))) (by simp),
      ite_eq_left (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

private theorem sum_lt_lem_13 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (f : ℕ → ℝ) :
    ∑ i : Fin n, (aux_sym_3699 o (α, i) : ℝ) * f i = if 0 < o α then f (o α - 1) else 0 := by
  rw [← sum_lt_lem_14 ho]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [aux_sym_3699]
  split_ifs <;> simp

private theorem aux_lt_lem_1139 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (l : ℕ) :
    aux_sym_5807 (fun j : Fin n => aux_sym_3699 o (α, j)) l = if l < o α then 1 else 0 := by
  rw [aux_sym_5807, Finset.sum_congr rfl (g := fun i : Fin n =>
      if (i : ℕ) + 1 = o α then (if l ≤ (i : ℕ) then (1 : ℝ≥0) else 0) else 0)
    fun i _ => by simp only [aux_sym_3699]; split_ifs <;> rfl,
    sum_lt_lem_14 ho fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega

private theorem aux_eq_lem_9369 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (κ : ℝ) :
    AuxNs1028.aux_sym_127 n κ (fun j : Fin n => aux_sym_3699 o (α, j)) = o α * κ := by
  rw [AuxNs1028.aux_sym_127, Finset.sum_congr rfl fun i _ => mul_assoc _ _ _,
    sum_lt_lem_13 o ho fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    ring
  · simp [Nat.eq_zero_of_not_pos h]

private theorem sum_lem_262 [Fintype σ] [DecidableEq σ] {A : AuxStruct6} (S : AuxNs218 A n) {o o' : σ → ℕ}
    (ho : ∀ α, o α ≤ n) (ho' : ∀ α, o' α ≤ n) :
    aux_decl_973 S (fun q => (aux_sym_3699 o q : ℝ)) (fun q => (aux_sym_3699 o' q : ℝ)) =
      (∑ α, min (o α) (o' α) : ℕ) * S.κ := by
  simp only [aux_decl_973, Fintype.sum_prod_type]
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  have inner : ∀ i : Fin n, ∑ β, ∑ j : Fin n,
      (aux_sym_3699 o (α, i) : ℝ) * aux_decl_156 σ n S.κ (α, i) (β, j) * aux_sym_3699 o' (β, j) =
        (aux_sym_3699 o (α, i) : ℝ) *
          if 0 < o' α then ((min (i : ℕ) (o' α - 1) : ℕ) + 1) * S.κ else 0 := by
    intro i
    rw [Finset.sum_eq_single α
      (fun β _ hβ => Finset.sum_eq_zero fun j _ => by simp [aux_decl_156, Ne.symm hβ]) (by simp),
      ← sum_lt_lem_13 o' (ho' α) fun j => ((min (i : ℕ) j : ℕ) + 1 : ℝ) * S.κ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [aux_decl_156, ite_true]
    ring
  rw [Finset.sum_congr rfl fun i _ => inner i,
    sum_lt_lem_13 o (ho α) fun i => if 0 < o' α then ((min i (o' α - 1) : ℕ) + 1 : ℝ) * S.κ else 0]
  split_ifs with h h'
  · rw [show min (o α) (o' α) = min (o α - 1) (o' α - 1) + 1 by omega]
    push_cast
    ring
  · simp [Nat.eq_zero_of_not_pos h']
  · simp [Nat.eq_zero_of_not_pos h]

theorem aux_lem_30838 : auxDef_11264 := by
  intro A n S σ _ _ o ho
  have aux_sym_5270 := S.fld_2906
  refine ⟨?_, ?_, fun α l => aux_lt_lem_1139 o (ho α) l, fun o' ho' => sum_lem_262 S ho ho', ?_⟩
  · simp only [aux_sym_1573, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [sum_lem_262 S ho ho, Real.sq_sqrt (by positivity)]
    simp
  · rw [Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.sum_congr rfl fun i _ => (mul_one (aux_sym_3699 o (α, i) : ℝ)).symm,
      sum_lt_lem_13 o (ho α) fun _ => 1]
    split_ifs with h
    · exact_mod_cast h
    · positivity
  · intro B _ top bot hP
    have hb : ∀ β, o (bot β) ≤ n := fun β => ho _
    refine ⟨fun β l => ?_, ?_⟩
    · simp only [aux_lt_lem_1139 o (ho _), hP.2 β]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp
    · simp only [aux_eq_lem_9369 o (ho _), finsetCardDef_61, Finset.card_filter]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hP.2 β]
      split_ifs with h
      · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]
        ring
      · simp [not_not.mp h]

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end
