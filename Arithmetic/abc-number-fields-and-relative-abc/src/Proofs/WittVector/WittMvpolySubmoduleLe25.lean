import Proofs.WittVector.WittMvpolyMatrix79
import Proofs.WittVector.WittMvpolyMatrixLe10
import Proofs.General.AuxLeLemmas155
import Proofs.NumberField.NumberFieldPlaceMvpoly138
import Proofs.WittVector.WittNumberFieldMvpolyEq8
import Proofs.WittVector.WittMvpolyRingHom48
import Proofs.WittVector.WittMvpolyMatrixEq28
import Proofs.WittVector.WittMvpolySubmoduleDefs4
import Proofs.WittVector.WittMvpolySubmodule111
import Proofs.WittVector.WittMvpolyMatrixMem20
import Proofs.WittVector.WittMvpolyMatrix85
import Proofs.WittVector.WittMvpolySubmodule121
import Proofs.WittVector.WittMvpolyPoly75

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

namespace AuxNs2814

theorem sum_le_of_prime_lem_4 (p : ℕ) [Fact p.Prime] (m Γ : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : aux_sym_87 fun _ : ι => m + 1) : index p m Γ I ≤ Γ * ∑ l, aux_sym_8248 p I l := by
  simp only [index, aux_sym_8248, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) ≤ I v * (p ^ v.1.2 * Γ) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = Γ * (I v * p ^ v.1.2) := by ring

theorem aux_lem_26 (aux_sym_8186 : aux_sym_280.wittPrimeDef_11) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (a : ℝ) (y : S)
    (hy : y ∈ submoduleDef_114 p K n x a) : ∀ N : ℕ, y ^ N ∈ submoduleDef_114 p K n x (N * a)
  | 0 => by simpa using (aux_sym_8186 p K n η S x).2.1
  | N + 1 => by
    rw [pow_succ]
    have := (aux_sym_8186 p K n η S x).2.2.1 _ _ _ _ (aux_lem_26 aux_sym_8186 p K n x a y hy N) hy
    convert this using 2
    push_cast; ring

theorem coeff_of_witt_lem_6 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (a : WittVector p S) :
    ∀ n : ℕ, (a ^ n).coeff 0 = a.coeff 0 ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, WittVector.mul_coeff_zero, coeff_of_witt_lem_6 a n, pow_succ]

end AuxNs2814

open AuxNs2814

theorem aux_lem_5420 : AuxNs2814 := by
  intro aux_sym_8186 dom G aux_sym_4734 m D
  obtain ⟨e, he, aux_sym_9899⟩ := aux_sym_4734 m (D + 1)
  refine ⟨e, he, ?_⟩
  intro p _ W T θ B t g k K S η _ _ _ _ _ s r φ P ρ Q z w 𝔅 hc hG hk aux_sym_8976
  have hs := hc.size
  have hp : G m (D + 1) < p := hG.trans_lt hc.fld_477
  have hgk : ((g + 1) * (g * (g + 1)) : ℕ) ≤ k := by
    refine le_trans ?_ hk
    calc (g + 1) * (g * (g + 1)) ≤ (g + 2) * ((g + 2) * (g + 2)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (g + 2) * ((g + 2) * (g + 2)) * (g + 2) := Nat.le_mul_of_pos_right _ (by omega)
      _ = (g + 2) ^ 4 := by ring
  have key := aux_sym_9899 p hp K S (Fin s ⊕ Fin r) Q z.x 𝔅 P.l₁ t hc.aux_sym_1567.1 hc.aux_sym_1567.2.1 fun I
      hI => by
    refine aux_sym_8976 I ?_
    rw [dom p m _ I, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      div_le_iff₀ (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m)] at hI
    have hsum : ∑ l, aux_sym_8248 p I l ≤ ((s + r - 1) * (D + 1) + 1) * p ^ m := by exact_mod_cast hI
    have aux_sym_6094 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    calc index p m (auxDef_6542 m D (s + r)) I
        ≤ auxDef_6542 m D (s + r) * (((s + r - 1) * (D + 1) + 1) * p ^ m) :=
          (sum_le_of_prime_lem_4 p m _ I).trans (Nat.mul_le_mul_left _ hsum)
      _ < (auxDef_1690 m D (s + r) + 1) * p ^ m := by
          rw [auxDef_1690, ← mul_assoc, add_mul, one_mul]; omega
  have lw := aux_sym_8186 p K (m + 1) η S w
  constructor
  · intro f
    obtain ⟨hxs, hβ, -⟩ := hc.aux_sym_1605.2 f
    have le := aux_sym_8186 p K (m + 1) _ S (P.aux_sym_201 z none f)
    by_cases hpos : 0 ≤ (P.shape f).e P.l₁
    · rw [hβ]
      simp only [hpos, ↓reduceIte]
      rw [coeff_of_witt_lem_6, ← pow_mul]
      have hxe : z.x P.l₁ = z.u (P.shape f).real ^ ((P.shape f).e P.l₁).toNat * z.u' f P.l₁ := by
        have h := (hxs P.l₁).1
        rwa [Int.toNat_eq_zero.2 (by omega), pow_zero, mul_one] at h
      have hW : (((P.shape f).e P.l₁).toNat : ℝ) ≤ W := by
        have := ((hc.aux_sym_9480.2.2.2.1 f).1 P.l₁)
        exact_mod_cast (by omega : ((P.shape f).e P.l₁).toNat ≤ W)
      have h_step_13405 : AuxNs1362 p K (m + 1) (P.aux_sym_201 z none f) ((W + 1 : ℕ) : ℝ)
          (WittVector.teichmuller p ((z.x P.l₁).coeff 0)) := by
        intro j hj
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [WittVector.teichmuller_coeff_zero, hxe, WittVector.mul_coeff_zero, coeff_of_witt_lem_6]
          have hu : (z.u (P.shape f).real).coeff 0 ∈ submoduleDef_114 p K (m + 1) (P.aux_sym_201 z none f)
              ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
            le.2.2.2.1 (Sum.inl (Sum.inl (Sum.inl none))) 0 (Nat.succ_pos m)
          have hu' : (z.u' f P.l₁).coeff 0 ∈ submoduleDef_114 p K (m + 1) (P.aux_sym_201 z none f)
              ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
            le.2.2.2.1 (Sum.inl (Sum.inl (Sum.inl (some P.l₁)))) 0 (Nat.succ_pos m)
          refine le.1 ?_ (le.2.2.1 _ _ _ _ (aux_lem_26 aux_sym_8186 p K (m + 1) _ _ _ hu _) hu')
          have hc0 : (0 : ℝ) ≤ (p : ℝ) ^ (0 + 1) / p ^ (m + 1) := by positivity
          calc (((P.shape f).e P.l₁).toNat : ℝ) * ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) +
                (1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)
              = ((((P.shape f).e P.l₁).toNat : ℝ) + 1) * ((p : ℝ) ^ (0 + 1) / p ^ (m + 1)) := by
                push_cast; ring
            _ ≤ ((W : ℝ) + 1) * ((p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith) hc0
            _ = ((W + 1 : ℕ) : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1) := by push_cast; ring
        · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]
          exact zero_mem _
      have hA : submoduleDef_114 p K (m + 1) (fun _ : Unit => WittVector.teichmuller p ((z.x P.l₁).coeff 0))
          ((G m (D + 1) * (t + 1) : ℕ) : ℝ) ≤ submoduleDef_114 p K (m + 1) (P.aux_sym_201 z none f) (k : ℝ) :=
        (le.2.2.2.2.2.2.2 Unit _ (W + 1) _ fun _ => h_step_13405).trans (le.1 (by
          exact_mod_cast (Nat.mul_le_mul (by omega : W + 1 ≤ g + 1)
            (Nat.mul_le_mul hG (by omega : t + 1 ≤ g + 1))).trans hgk))
      have hB : submoduleDef_114 p K (m + 1) z.x ((G m (D + 1) * (t + 1) : ℕ) : ℝ) ≤
          submoduleDef_114 p K (m + 1) w (k : ℝ) :=
        (lw.2.2.2.2.2.2.2 _ z.x g _ fun l => (hc.elements.1 l).1).trans (lw.1 (by
          exact_mod_cast (Nat.mul_le_mul (by omega : g ≤ g + 1)
            (Nat.mul_le_mul hG (by omega : t + 1 ≤ g + 1))).trans hgk))
      exact sup_le_sup (mul_le_mul' le_rfl hA) (mul_le_mul' le_rfl hB) key
    · rw [hβ]
      simp only [hpos, ↓reduceIte]
      rw [coeff_of_witt_lem_6, ← pow_mul]
      have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
          ((z.x P.l₁).coeff 0 ^ (e * p ^ m)))
        (le.1 (Nat.cast_nonneg k) le.2.1)
      rw [mul_one] at h
      exact Submodule.mem_sup_left h
  · obtain ⟨a', ha', aux_sym_7472⟩ := (hc.units.1 P.l₁).2
    refine ⟨a'.coeff 0 ^ (e * p ^ m), ?_, ?_⟩
    · have h0 := aux_lem_26 aux_sym_8186 p K (m + 1) w _ _ (aux_sym_7472 0 (Nat.succ_pos m)) (e * p ^ m)
      refine lw.1 ?_ h0
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      have : ((e * p ^ m : ℕ) : ℝ) * ((g : ℝ) * (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) =
          (e * g : ℕ) := by
        push_cast; field_simp; ring
      rw [this]
      exact_mod_cast (Nat.mul_le_mul (he.trans hG) le_rfl).trans
          (le_trans (Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_right _ (by omega))) hgk)
    · rw [← mul_pow, ← WittVector.mul_coeff_zero, ha']
      simp

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362 wittPrimeDef_11)
open aux_sym_5167.AuxNs1036.AuxNs3646

namespace AuxNs3188

theorem aux_le_lem_10260 {x g c k : ℕ} (h : x ≤ (g + 2) ^ c) (hc : c ≤ 100) (hk : (g + 2) ^ 100 ≤ k) :
    x ≤ k :=
  h.trans ((Nat.pow_le_pow_right (by omega) hc).trans hk)

theorem aux_le_lem_7016 {m D n g : ℕ} (hm : m ≤ g) (hn : n ≤ g) (hD : D + 1 ≤ g) :
    m + auxDef_6542 m D n + auxDef_1690 m D n + (g + 1) ^ 3 ≤ (g + 2) ^ 6 := by
  unfold auxDef_1690 auxDef_6542
  have ha : (n - 1) * (D + 1) + 1 ≤ g * g + 1 := by
    have := Nat.mul_le_mul ((Nat.sub_le n 1).trans hn) hD
    omega
  have hΓ : 2 * m * ((n - 1) * (D + 1) + 3) + 2 ≤ 2 * g * (g * g + 3) + 2 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm)
        (show (n - 1) * (D + 1) + 3 ≤ g * g + 3 by omega)
    omega
  have hΘ := Nat.mul_le_mul hΓ ha
  have key : g + (2 * g * (g * g + 3) + 2) + (2 * g * (g * g + 3) + 2) * (g * g + 1) + (g + 1) ^ 3 ≤
      (g + 2) ^ 6 := by
    ring_nf
    nlinarith [Nat.zero_le (g ^ 6), Nat.zero_le (g ^ 5), Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3),
      Nat.zero_le (g ^ 2)]
  omega

theorem aux_le_lem_7051 {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : 2 * g + w + 2 ≤ (g + 2) ^ 7 := by
  have h1 : g + 2 ≤ (g + 2) ^ 6 := Nat.le_self_pow (by norm_num) _
  have h2 : (g + 2) ^ 7 = (g + 2) ^ 6 * (g + 2) := pow_succ _ _
  nlinarith

theorem aux_sym_4947 {m s r D L : ℕ} (hs : 1 ≤ s) (hL : L ≤ s + 1) :
    (auxDef_1690 m D (s + r) + 1) * L + 1 ≤ 10 * (m + 1) * ((s + r + 1) * (D + 2)) ^ 3 := by
  unfold auxDef_1690 auxDef_6542
  set X := (s + r + 1) * (D + 2) with hX
  set a := (s + r - 1) * (D + 1) + 1 with ha
  have hX1 : s + 1 ≤ X := by nlinarith
  have hva : a + 2 ≤ X := by
    have h1 : (s + r - 1) * (D + 1) + (s + r - 1) + 2 * (D + 2) = (s + r + 1) * (D + 2) := by
      obtain ⟨q, hq⟩ : ∃ q, s + r = q + 1 := ⟨s + r - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel]
      ring
    omega
  have hΓ : 2 * m * (a + 2) + 2 ≤ 2 * (m + 1) * X := by nlinarith
  have hΘ : (2 * m * (a + 2) + 2) * a + 1 ≤ 2 * (m + 1) * X * X := by
    have := Nat.mul_le_mul hΓ (show a ≤ X - 1 by omega)
    have hX2 : 2 * (m + 1) * X * (X - 1) + 1 ≤ 2 * (m + 1) * X * X := by
      obtain ⟨q, hq⟩ : ∃ q, X = q + 1 := ⟨X - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel]
      nlinarith
    omega
  have e : 2 * m * ((s + r - 1) * (D + 1) + 3) + 2 = 2 * m * (a + 2) + 2 := by rw [ha]
  rw [e]
  have hL' : L ≤ X := by omega
  calc ((2 * m * (a + 2) + 2) * a + 1) * L + 1 ≤ 2 * (m + 1) * X * X * X + X := by
        have := Nat.mul_le_mul hΘ hL'
        omega
    _ ≤ 10 * (m + 1) * X ^ 3 := by
        have : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) X
        nlinarith

theorem aux_le_lem_5612 (m D n : ℕ) : 2 * m + 2 ≤ auxDef_6542 m D n := by
  unfold auxDef_6542
  have := Nat.mul_le_mul_left (2 * m) (show 1 ≤ (n - 1) * (D + 1) + 3 by omega)
  omega

theorem aux_le_lem_318 {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) : 2 * g * (n * d) ≤ (g + 2) ^ 4 := by
  have h1 : 2 * g * (n * d) ≤ 2 * g * (g * g) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hd)
  have h2 : g * g * g ≤ (g + 2) ^ 3 :=
    calc g * g * g = g ^ 3 := by ring
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : (g + 2) ^ 4 = (g + 2) ^ 3 * (g + 2) := pow_succ _ _
  have h4 := Nat.mul_le_mul_left ((g + 2) ^ 3) (show 2 ≤ g + 2 by omega)
  have e : 2 * g * (g * g) = 2 * (g * g * g) := by ring
  linarith

theorem aux_le_lem_4825 {e g : ℕ} (he : e ≤ g) : e * g ≤ (g + 2) ^ 2 := by nlinarith

theorem aux_le_lem_2331 {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : (g + w + 2) ^ 5 + (g + 2) ^ 4 ≤
    (g + 2) ^ 36 := by
  have h5 : (g + w + 2) ^ 5 ≤ ((g + 2) ^ 7) ^ 5 :=
      Nat.pow_le_pow_left (by have := aux_le_lem_7051 hw; omega) 5
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 35 := Nat.pow_le_pow_right (by omega) (by norm_num)
  rw [← pow_mul] at h5
  have h_step_48463 : (g + 2) ^ 36 = (g + 2) ^ 35 * (g + 2) := pow_succ _ _
  have h2 := Nat.mul_le_mul_left ((g + 2) ^ 35) (show 2 ≤ g + 2 by omega)
  norm_num at h5
  linarith

theorem aux_le_lem_3787 {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : (2 * g + w + 2) ^ 11 ≤ (g + 2) ^ 77 := by
  have h := Nat.pow_le_pow_left (aux_le_lem_7051 hw) 11
  rwa [← pow_mul] at h

def aux_sym_104 (s L Θ a : ℕ) : Option (Fin (s + 1)) :=
  if a < (Θ + 1) * L then some ⟨s - a % L, by omega⟩ else none

def aux_decl_143 {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m Γ T Θ L e : ℕ) {K S : Type} [Field K]
    [CommRing S]
    [Algebra K S] (P : aux_sym_3711 s r φ) (z : AuxNs117 s r φ (WittVector p S))
        (Q : AuxNs536 K (m + 1) (Fin s ⊕ Fin r)) (a : ℕ) :
    Set S :=
  if a < (Θ + 1) * L then aux_sym_2280 p m Γ T (a / L) (s - a % L) P z Q else
      {(z.x P.l₁).coeff 0 ^ (e * p ^ m)}

theorem submodule_i_union_lt_of_witt_lem {s r : ℕ} {φ : Type} {p : ℕ} [Fact p.Prime] {m Γ T Θ L e : ℕ} {K S : Type}
    [Field K]
    [CommRing S] [Algebra K S] {P : aux_sym_3711 s r φ} {z : AuxNs117 s r φ (WittVector p S)}
    {Q : AuxNs536 K (m + 1) (Fin s ⊕ Fin r)}
    {a θ' j : ℕ} (hθ : θ' ≤ Θ) (hjs : j ≤ s) (h_step_316 : s < j + L) (ha : θ' * L + (s - j) < a) :
    aux_sym_2280 p m Γ T θ' j P z Q ⊆
      (Submodule.span K (⋃ b < a, aux_decl_143 p m Γ T Θ L e P z Q b) : Set S) := by
  have hL : 0 < L := by omega
  have hlt : s - j < L := by omega
  have hc : s - j + θ' * L < (Θ + 1) * L := by nlinarith
  have aux_sym_2075 : (s - j + θ' * L) / L = θ' := by
    rw [Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hlt, zero_add]
  have aux_sym_3024 : (s - j + θ' * L) % L = s - j := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  intro y hy
  refine Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨s - j + θ' * L, by omega, ?_⟩)
  unfold aux_decl_143
  simp only [hc, ↓reduceIte, aux_sym_2075, aux_sym_3024, Nat.sub_sub_self hjs]
  exact hy

section Spaces
variable {p : ℕ} [Fact p.Prime] {K S : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]

omit [CharP K p] in
theorem le_of_witt_mvpoly_lem (h_step_14193 : AuxNs5440) {s r m k k' : ℕ} {φ : Type}
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : AuxNs117 s r φ (WittVector p S))
    (h : k ≤ k') :
    wittMvpolySubmoduleDef_19 p m k ρ z ≤ wittMvpolySubmoduleDef_19 p m k' ρ z := by
  unfold wittMvpolySubmoduleDef_19
  exact h_step_14193 p K S (Fin r × Option (Fin s)) (Fin r × Option (Fin s)) (m + 1) k k'
    (aux_decl_31 (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z) id h

theorem aux_lem_13978 (hL : wittPrimeDef_11) (h_step_14193 : AuxNs5440) {s r m c k k' : ℕ} {φ η ξ : Type}
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : AuxNs117 s r φ (WittVector p S))
    (w : η → WittVector p S) (y : ξ → WittVector p S) (b : S) (𝔄 : Submodule K S) (hc : c ≤ k)
    (hk : k' ≤ k) :
    Submodule.span K {b} * submoduleDef_114 p K (m + 1) y c ⊔ (𝔄 ⊔ wittMvpolySubmoduleDef_19 p m k' ρ z) * submoduleDef_114 p K
        (m + 1) w c ≤
      Submodule.span K {b} * submoduleDef_114 p K (m + 1) y k ⊔ (𝔄 ⊔ wittMvpolySubmoduleDef_19 p m k ρ z) * submoduleDef_114 p K
          (m + 1) w k :=
  sup_le_sup (mul_le_mul' le_rfl (aux_lem_8859 hL _ (by exact_mod_cast hc)))
    (mul_le_mul' (sup_le_sup_left (le_of_witt_mvpoly_lem h_step_14193 ρ z hk) _)
        (aux_lem_8859 hL w (by exact_mod_cast hc)))

theorem aux_le_lem_769 (hL : wittPrimeDef_11) {n h_step_17870 c₄ k : ℕ} {η ξ : Type} (w : η → WittVector p S)
    (y : ξ → WittVector p S)
    (b : S) (𝔄 𝓡 : Submodule K S) (hc : h_step_17870 + c₄ ≤ k) :
    Submodule.span K {b} * submoduleDef_114 p K n y c₄ ⊔ 𝔄 * submoduleDef_114 p K n w h_step_17870 * submoduleDef_114 p K n w c₄ ≤
      Submodule.span K {b} * submoduleDef_114 p K n y k ⊔ (𝔄 ⊔ 𝓡) * submoduleDef_114 p K n w k := by
  refine sup_le_sup (mul_le_mul' le_rfl (aux_lem_8859 hL _
      (by exact_mod_cast (show c₄ ≤ k by omega)))) ?_
  rw [mul_assoc]
  refine mul_le_mul' le_sup_left (Submodule.mul_le.mpr fun y hy y' hy' => ?_)
  exact aux_lem_8859 hL w (show (h_step_17870 : ℝ) + c₄ ≤ k by exact_mod_cast hc)
      (aux_mem_lem_1003 hL w hy hy')

end Spaces

end AuxNs3188

theorem aux_lem_31176 : AuxNs3188 := by
  intro h_step_39245 hL h_step_15989 h_step_109 h_step_14193 _ h_step_49494 h_step_5485 G h_step_46538 m D
  obtain ⟨e, he, hE⟩ := h_step_46538 m D
  refine ⟨e, he, fun s r W T θ B t g φ P hN h_step_24382 hB hg => ?_⟩
  have hj₁ : 1 ≤ P.j₁ := hN.1
  have hjs : P.j₁ ≤ s := hN.2.1
  set Γ := auxDef_6542 m D (s + r)
  set Θ := auxDef_1690 m D (s + r)
  set L := s + 1 - P.j₁
  have h_step_14704 : 0 < L := by omega
  refine ⟨(Θ + 1) * L + 1, AuxNs3188.aux_sym_4947 (by omega) (by omega),
      AuxNs3188.aux_sym_104 s L Θ, ?_, ?_⟩
  · intro a j h
    unfold AuxNs3188.aux_sym_104 at h
    split_ifs at h with ha
    cases h
    have := Nat.mod_lt a h_step_14704
    simp only
    omega
  intro p _ hp K S η _ _ _ _ _ ρ Q z w hρ h_step_32164 h_step_10327 h_step_6948 h_step_12484 h_step_26641 h_step_42791 h_step_45572 k hk
  have hC : P.WittMvpolyPrimeStruct p m D W T θ B e t g K S η ρ Q z w :=
    ⟨hN, h_step_24382, hB, by omega, hp, hρ, h_step_32164, h_step_10327, h_step_6948, h_step_12484, h_step_26641, h_step_42791, h_step_45572⟩
  have h_step_9502 : ∀ l, AuxNs1362 p K (m + 1) w g (z.x l) ∧ ∀ aux_sym_2730,
      AuxNs1362 p K (m + 1) w g (z.ν l aux_sym_2730) := h_step_45572.1
  obtain ⟨-, aux_sym_8921, -⟩ := h_step_32164
  set kw := m + Γ + Θ + (g + 1) ^ 3 with h_step_20801
  have h_step_44221 : kw ≤ (g + 2) ^ 6 := AuxNs3188.aux_le_lem_7016 (by omega) (by omega) (by omega)
  have h_step_32461 : 2 * m + 2 ≤ Γ := AuxNs3188.aux_le_lem_5612 m D (s + r)
  set gen := AuxNs3188.aux_decl_143 p m Γ T Θ L e P z Q with hgen
  set aux_sym_3765 := submoduleDef_114 p K (m + 1) w ((g + kw + 2) ^ 5 : ℕ)
  have h_step_16022 : ∀ a aux_sym_10320, aux_sym_10320 ≤ Θ → aux_sym_10320 * L + (s - P.j₁) < a →
      AuxNs1402 p m Γ (aux_sym_10320 + 1) z.x Q (Submodule.span K (⋃ b < a, gen b) * aux_sym_3765) := fun a aux_sym_10320 hθ hlt =>
    h_step_5485 p m D W T θ B e t g Γ aux_sym_10320 kw K S η s r φ P ρ Q z w _ hC rfl hθ (by omega)
      (AuxNs3188.submodule_i_union_lt_of_witt_lem hθ hjs (by omega) hlt)
  have aux_sym_3753 : (1 : S) ∈ submoduleDef_114 p K (m + 1) w k :=
    aux_lem_8859 hL w (Nat.cast_nonneg k) (hL p K (m + 1) η S w).2.1
  have hQ := h_step_15989 p m K _ Q ((s + r) * (D + 1)) fun b hb =>
    calc ∑ l, aux_sym_8248 p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => aux_sym_8921 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hcols : ∀ j l aux_sym_2730, AuxNs1362 p K (m + 1) w (2 * g : ℕ) (P.aux_sym_900 z j l aux_sym_2730) := by
    intro j l aux_sym_2730
    have hf : AuxNs1362 p K (m + 1) w g (P.aux_sym_288 z j l aux_sym_2730) := by
      unfold aux_sym_3711.aux_sym_288
      split_ifs
      · exact (h_step_9502 l).2 _
      · exact witt_lem_35 hL w g
      · exact aux_lem_13488 hL w g
    rw [two_mul]
    exact of_witt_lem_25 hL w (h_step_9502 l).1 hf
  have h_step_38591 : ∀ θ' j, aux_sym_2280 p m Γ T θ' j P z Q ⊆ (submoduleDef_114 p K (m + 1) w k : Set S) := by
    rintro θ' j _ ⟨I, -, -, rfl⟩
    have hx : ∀ l, AuxNs1362 p K (m + 1) w (2 * g : ℕ) (z.x l) := fun l =>
      of_witt_lem_48 hL w (by exact_mod_cast (show g ≤ 2 * g by omega)) (h_step_9502 l).1
    refine aux_lem_8859 hL w ?_ (h_step_109 p m (2 * g) ((s + r) * (D + 1)) K S _ _ η z.x
        (P.aux_sym_900 z j) w Q I hQ hx
      fun l aux_sym_2730 => hcols j l aux_sym_2730)
    exact_mod_cast AuxNs3188.aux_le_lem_10260
        (AuxNs3188.aux_le_lem_318 (by omega) (by omega)) (by norm_num) hk
  have aux_sym_5406 : (z.x P.l₁).coeff 0 ^ (e * p ^ m) ∈ submoduleDef_114 p K (m + 1) w k := by
    have h0 := aux_lem_4412 hL w ((h_step_9502 P.l₁).1 0 (by omega)) (e * p ^ m)
    refine aux_lem_8859 hL w ?_ h0
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have e1 : ((e * p ^ m : ℕ) : ℝ) * ((g : ℝ) * (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) =
        ((e * g : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [e1]
    exact_mod_cast AuxNs3188.aux_le_lem_10260 (AuxNs3188.aux_le_lem_4825 (by omega))
        (by norm_num) hk
  have aux_sym_10873 : (g + kw + 2) ^ 5 + (g + 2) ^ 4 ≤ k :=
    AuxNs3188.aux_le_lem_10260 (AuxNs3188.aux_le_lem_2331 h_step_44221) (by norm_num) hk
  refine h_step_39245 K S φ (submoduleDef_114 p K (m + 1) w k) (wittMvpolySubmoduleDef_19 p m k ρ z) _ _ gen aux_sym_3753 ?_ ?_
  · intro a ha y hy
    by_cases h_step_4123 : a < (Θ + 1) * L
    · have hy' : y ∈ aux_sym_2280 p m Γ T (a / L) (s - a % L) P z Q := by
        simpa only [hgen, AuxNs3188.aux_decl_143, h_step_4123, ↓reduceIte] using hy
      refine ⟨h_step_38591 _ _ hy', fun f => ?_⟩
      have aux_sym_3024 := Nat.mod_lt a h_step_14704
      have hθ : a / L ≤ Θ := Nat.lt_succ_iff.mp
          (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h_step_4123))
      have hdm : a / L * L + a % L = a := Nat.div_add_mod' a L
      have aux_sym_9871 : AuxNs3188.aux_sym_104 s L Θ a = some ⟨s - a % L, by omega⟩ := by
        simp [AuxNs3188.aux_sym_104, h_step_4123]
      have h_step_44622 : AuxNs1402 p m Γ (a / L) z.x Q (Submodule.span K (⋃ b < a, gen b) * aux_sym_3765) := by
        obtain ⟨q, hq⟩ : ∃ q, a / L = q := ⟨_, rfl⟩
        rw [hq] at hdm hθ ⊢
        rcases q with _ | q
        · intro I hI
          rw [zero_mul] at hI
          exact absurd hI (Nat.not_lt_zero _)
        · rw [Nat.succ_mul] at hdm
          exact h_step_16022 a q (by omega) (by omega)
      have hst := h_step_49494 p m D W T θ B e t g Γ (a / L) kw K S η s r φ P ρ Q z w
        (Submodule.span K (⋃ b < a, gen b)) ⟨s - a % L, by omega⟩ f hC h_step_32461
        (by rw [h_step_20801]; exact Nat.add_le_add_right (Nat.add_le_add_left hθ _) _) h_step_44622
        (by simp only; omega)
        (fun j' hj' h_step_30113 => by
          simp only at hj'
          exact AuxNs3188.submodule_i_union_lt_of_witt_lem hθ h_step_30113 (by omega) (by omega)) hy'
      have h_step_40498 : (2 * g + kw + 2) ^ 11 ≤ k :=
        AuxNs3188.aux_le_lem_10260 (AuxNs3188.aux_le_lem_3787 h_step_44221) (by norm_num) hk
      show y ∈ Submodule.span K {(z.β (AuxNs3188.aux_sym_104 s L Θ a) f).coeff 0 ^ p ^ m} *
          submoduleDef_114 p K (m + 1) (P.aux_sym_201 z (AuxNs3188.aux_sym_104 s L Θ a) f) k ⊔ _
      rw [aux_sym_9871]
      exact AuxNs3188.aux_lem_13978 hL h_step_14193 ρ z w _ _ _ h_step_40498
        (AuxNs3188.aux_le_lem_10260 h_step_44221 (by norm_num) hk) hst
    · have h_step_31754 : a = (Θ + 1) * L := by omega
      have hy' : y = (z.x P.l₁).coeff 0 ^   (e * p ^ m) := by
        simpa only [hgen, AuxNs3188.aux_decl_143,  h_step_4123, ↓reduceIte, Set.mem_singleton_iff]
            using hy
      subst hy'
      refine ⟨aux_sym_5406, fun f => ?_⟩
      have aux_sym_9871 : AuxNs3188.aux_sym_104 s      L Θ a = none := by simp [AuxNs3188.aux_sym_104, h_step_4123]
      obtain ⟨h1, -⟩ := hE p W T θ B t g    ((g + 2) ^ 4) K S η s r φ P ρ Q z w
        (Submodule.span K (⋃ b < a, gen b)  * aux_sym_3765) hC (by omega) le_rfl
        (h_step_16022 a Θ le_rfl (by rw [h_step_31754, Nat.succ_mul]; omega))
      show _ ∈ Submodule.span K {(z.β (AuxNs3188.aux_sym_104 s L Θ a) f).coeff 0 ^ p ^ m} *
          submoduleDef_114 p K (m + 1) (P.aux_sym_201 z  (AuxNs3188.aux_sym_104 s L Θ a) f) k ⊔ _
      rw [aux_sym_9871]
      exact AuxNs3188.aux_le_lem_769 hL w _          _ _ _ aux_sym_10873 (h1 f)
  · obtain ⟨-, y, hy, hxy⟩ := hE p W T θ B t g ((g + 2) ^ 4) K S η s r φ P ρ Q z w
      (Submodule.span K (⋃ b < (Θ + 1) * L + 1, gen b) * aux_sym_3765) hC (by omega) le_rfl
      (h_step_16022 _ Θ le_rfl (by rw [Nat.succ_mul]; omega))
    rw [← hxy]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.subset_span ?_))
        (aux_lem_8859 hL w ?_ hy)
    · refine Set.mem_iUnion₂.mpr ⟨(Θ + 1) * L, by omega, ?_⟩
      simp only [hgen, AuxNs3188.aux_decl_143, lt_irrefl, ↓reduceIte, Set.mem_singleton_iff]
    · exact_mod_cast AuxNs3188.aux_le_lem_10260 le_rfl (by norm_num) hk

end aux_sym_5167.AuxNs1036

end

namespace aux_sym_5167.AuxNs1036

theorem aux_lem_12562 : auxDef_1996 :=
  aux_lem_22367 aux_lem_18477 aux_lem_9367 aux_sym_9186 aux_decl_500 aux_lem_1136
      aux_lem_29130 aux_lem_797 aux_sym_3914 aux_lem_19230 aux_lem_12195 aux_lem_6994 aux_lem_30368
          aux_lem_5813 aux_lem_5402 aux_lem_14013 aux_lem_26514 aux_lem_31449 aux_lem_5420
              aux_lem_31176

end aux_sym_5167.AuxNs1036
