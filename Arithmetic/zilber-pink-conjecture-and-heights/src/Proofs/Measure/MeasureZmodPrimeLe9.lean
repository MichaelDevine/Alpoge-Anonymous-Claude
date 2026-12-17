module

public import Proofs.Topology.ZmodPrimeFilter21
public import Proofs.Measure.MeasureZmodEventually10
public import Proofs.Measure.MeasureZmodEventually2
public import Proofs.Measure.MeasureEventuallyFilter9
public import Proofs.Measure.MeasureZmodEventually3
public import Proofs.Measure.MeasureFilterDistLe5
public import Proofs.Measure.MeasureEventuallyFilterLe29

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_2357
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

section AuxNs896
variable [K : AuxNs34] {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ}

theorem aux_lem_201 {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in aux_decl_282,
    (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [eventually_lt_lem_7, eventually_lem_13] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

theorem AuxNs4656.mono {j a a' c c' : ℕ} (h : AuxNs4656 d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') :
    AuxNs4656 d n C₀ j a' c' := by
  filter_upwards [h, aux_lem_201 ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem AuxNs606.mono {C₁ : ℝ} {j a c c' : ℕ} (h : AuxNs606 d n C₀ C₁ j a c) (hc : c ≤ c') :
    AuxNs606 d n C₀ C₁ j a c' := by
  filter_upwards [h, aux_lem_201 (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

def auxDef_222 : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * auxDef_222 j + 1729
omit K in
theorem aux_eq_lem_1006 (j : ℕ) : auxDef_222 j + 1729 = 1729 * 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [auxDef_222, pow_succ]; omega

variable [aux_sym_5701 (n : ℝ)] [aux_sym_5701 (C₀ : ℝ)] [aux_sym_5701 C]

theorem aux_le_lem_2082 (hA : d.aux_decl_646 C) (h₀ : 10 ≤ C₀) :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 3) ≤ K.al → auxDef_222 j ≤ K.be → AuxNs4656 d n C₀ j a (auxDef_222 j) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => aux_lem_14273 hA a
  | succ j ih =>
    intro hj a₅ aux_sym_8854 hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a₅ + 3) = 1755 ^ j * (1755 * a₅ + 5265) := by ring
    have low : 1755 * a₅ + 5265 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ aux_sym_8854)
    rw [auxDef_222] at hbe ⊢
    obtain ⟨a₄, e₄, h₅⟩ := aux_sym_9019 hA h₀ hj a₅ (by omega)
    obtain ⟨a₃, e₃, h₄⟩ := aux_decl_324 hA h₀ hj a₄ (by omega)
    obtain ⟨a₂, e₂, h₃⟩ := aux_sym_162 hA h₀ hj a₃ (by omega)
    obtain ⟨a₁, e₁, h₂⟩ := aux_sym_105 hA h₀ hj a₂ (by omega)
    have hc := ih (Nat.le_of_lt hj) a₁ ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ aux_sym_8854)) (by omega)
    obtain ⟨c₂, f₂, k₂⟩ := h₂ (auxDef_222 j) (by omega)
    obtain ⟨c₃, f₃, k₃⟩ := h₃ c₂ (by omega)
    obtain ⟨c₄, f₄, k₄⟩ := h₄ c₃ (by omega)
    obtain ⟨h_step_17870, f₅, h_step_22847⟩ := h₅ c₄ (by omega)
    exact (h_step_22847 (k₄ (k₃ (k₂ hc)) (hc.mono (by omega) (by omega)))).mono le_rfl (by omega)

theorem aux_le_lem_9082 (hA : d.aux_decl_646 C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [aux_sym_5701 C₁] :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 12) ≤ K.al → auxDef_222 j + 225 ≤ K.be → AuxNs606 d n C₀ C₁ j a (auxDef_222 j + 224) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => (aux_lem_15166 hA h₀ C₁ a).mono (Nat.zero_le _)
  | succ j ih =>
    intro hj a' aux_sym_8854 hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a' + 12) = 1755 ^ j * (1755 * a' + 21060) := by ring
    have low : 1755 * a' + 21060 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ aux_sym_8854)
    have hS : auxDef_222 (j + 1) = 2 * auxDef_222 j + 1729 := rfl
    obtain ⟨a, aux_sym_10896, h⟩ := aux_lem_31249 hA h₀ C₁ hj a' (by omega)
    have h₁ := aux_le_lem_2082 hA h₀ (j + 1) hj a ((Nat.mul_le_mul_left _ (by omega)).trans aux_sym_8854) (by omega)
    have h₂ := ih (Nat.le_of_lt hj) a ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ aux_sym_8854)) (by omega)
    obtain ⟨c, aux_sym_4538, hc⟩ := h (auxDef_222 (j + 1)) (by omega)
    exact aux_sym_4538 ▸ hc h₁ (h₂.mono (by omega))

theorem eventually_le_lem_24 (hA : d.aux_decl_646 C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [aux_sym_5701 C₁] (aux_sym_8854 : 17 * 1755 ^ n ≤ K.al)
    {c : ℕ} (hc : 1729 * 2 ^ n ≤ c) (hbe : c ≤ K.be) : ∀ᶠ s : Sc in aux_decl_282, ∀ j : Fin n,
    ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) (z : ℝ), 10 * s.AuxNs4597 n C₀ ≤ z → z ≤ C₁ * s.J →
      aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) 5) ((aux_sym_5167.aux_sym_2357.AuxNs336 s) * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  refine eventually_all.2 fun j => ?_
  have h₁ : 1755 ^ ((j : ℕ) + 1) ≤ 1755 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₂ : 2 ^ ((j : ℕ) + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₃ := aux_eq_lem_1006 ((j : ℕ) + 1)
  exact (aux_le_lem_9082 hA h₀ C₁ (j + 1) j.2 5 (by omega) (by omega)).mono (by omega)
end AuxNs896

open Classical in
def AuxNs2910 {A : aux_sym_279} (d : AuxNs273 A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), AuxNs1114 (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J t : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, t ^ b / 2 ≤ l ∧ l ≤ t ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → aux_sym_231 (t⁻¹ ^ 2) l ≤ lo (t⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        AuxNs1114 (p := p) (A.res p) n (t⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').zmodDistNnrealDef_4 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : aux_sym_1797 → ℤ), C * t ≤ z → z ≤ C₁ * J → AuxNs131 J z L →
        ∃ (y : A.M.F) (aux_sym_8494 : Finset ℕ), A.AuxNs1526 y ∧ y.aux_sym_181 = 0 ∧
          y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √t) * (j + 1) * lo (t⁻¹ ^ 2) l * aux_sym_197 (t⁻¹ ^ 2) * z +
            t ^ C ∧
          (aux_sym_8494.card : ℝ) ≤ t⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ aux_sym_8494 → ∀ (E : aux_sym_1797 → ZMod ((p : ℕ) ^ n)) (I : Finset aux_sym_247), AuxNs2909 E →
            aux_sym_384.aux_sym_7508 (Setoid.ker E) I → aux_sym_384.aux_sym_7508 (Setoid.ker L) I →
            finsetDef_295 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.auxDef_6224 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * t⁻¹ ^ 5

theorem of_log_lem_18 {A : aux_sym_279} (d : AuxNs273 A) {C : ℝ} (h : d.aux_decl_646 C) {n C₀ m b c : ℕ} {C₁ J t : ℝ} (h₀ : 10 ≤ C₀)
    (aux_sym_6281 : n ≤ m) (h_step_21849 : C₀ ≤ m) (h_step_25502 : C₁ ≤ m) (aux_sym_10237 : C ≤ m) (hb : 17 * 1755 ^ n + m + 5 ≤ b)
    (hc : 1729 * 2 ^ n ≤ c)
    (hT : 10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ t) (h_step_41736 : t ^ (b * c) ≤ J) (aux_sym_5417 : Real.log J ≤ t) :
    AuxNs2910 d (fun p _ _ _ 𝒥 => AuxNs1004 (p := p) 𝒥) n C₀ C₁ b
      (max (b * c) (10 * ((n + 4) * C₀ + 21))) J t := by
  have two : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  let K : AuxNs34 := ⟨m, b - 1, c, t, by omega, by omega⟩
  have : aux_sym_5701 (n : ℝ) := ⟨Nat.cast_le.2 aux_sym_6281⟩
  have : aux_sym_5701 (C₀ : ℝ) := ⟨Nat.cast_le.2 h_step_21849⟩
  have : aux_sym_5701 C₁ := ⟨h_step_25502⟩
  have : aux_sym_5701 C := ⟨aux_sym_10237⟩
  have all := eventually_iff_lem_15.1 ((eventually_le_lem_24 (n := n) h h₀ C₁ (show _ ≤ b - 1 by omega) hc le_rfl).and
    ((eventually_le_lem_39 n (C₀ := C₀) (by omega)).and (eventually_lem_13.and (eventually_le_lem_51 2 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))))))
  have aux_sym_650 : (7 : ℝ) ≤ t := (aux_le_lem_720 (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have aux_sym_5952 : (7 : ℝ) ≤ J :=
    aux_sym_650.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans h_step_41736)
  have ok : ∀ l : ℝ, t ^ b / 2 ≤ l → l ≤ t ^ b → AuxNs34.AuxNs149 ⟨J, l⟩ := fun l hl hl' => by
    have aux_sym_5406 : t ^ (b - 1) ≤ l :=
      calc t ^ (b - 1) = t ^ (b - 1) * 2 / 2 := by ring
        _ ≤ t ^ (b - 1) * t / 2 := by gcongr; linarith
        _ = t ^ b / 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ l := hl
    refine ⟨hT, aux_sym_5406, ?_, aux_sym_5417⟩
    calc l ^ c ≤ (t ^ b) ^ c := pow_le_pow_left₀ (le_trans (by positivity) aux_sym_5406) hl' c
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  clear all ok hT h_step_41736 aux_sym_650
  have e_t : ∀ s : Sc, aux_decl_268 s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have aux_sym_600 : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    eq_of_finset_lem_204 (p := p) (A.res p) n _ Λ hη aux_sym_600 (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (aux_sym_5952.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.AuxNs4597 ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, aux_sym_8494, h_step_21078, h_step_52168⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, aux_sym_8494, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, h_step_21078, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 : (l : ℝ) ^ c ≤ t ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [aux_sym_5167.aux_sym_2357.AuxNs336, aux_sym_5167.aux_sym_2357.aux_sym_36, e_t]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have h_step_32633 : DependsOn (fun ω => E ω ≠ aux_sym_4713 _ L ω) (I : Set aux_sym_247) := fun ω ω' hω => by
      simp only [aux_sym_4713, iff_of_finset_lem_54.2 hI hω, iff_of_finset_lem_54.2 hI' hω]
    have := h_step_52168 ⟨p, h₁, h₂⟩ hp E ⟨hE, (eq_of_finset_lem_196 h_step_32633).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [aux_sym_5167.aux_sym_2357.aux_sym_5656, e_t]; linarith)

end aux_sym_5167.aux_sym_2357
