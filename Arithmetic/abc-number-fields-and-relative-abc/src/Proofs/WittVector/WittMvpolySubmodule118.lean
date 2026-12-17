import Proofs.WittVector.WittMvpolySubmodule109
import Proofs.WittVector.WittMvpolyPolyMono2

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V aux_sym_5167.aux_sym_10678.AuxNs243
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs5676 aux_sym_311 auxDef_230)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open Fintype (card)
open aux_sym_5167.aux_sym_10058

namespace AuxNs3082

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

theorem of_witt_lem_48 (hL : aux_sym_280.wittPrimeDef_11) {c c' : ℝ} {a : WittVector p S}
    (h : aux_sym_280.AuxNs1362 p K n x c a)
    (hc : c ≤ c') : aux_sym_280.AuxNs1362 p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

theorem of_witt_lem_9 (hL : aux_sym_280.wittPrimeDef_11) {c c' : ℕ} {a : WittVector p S}
    (h : aux_sym_280.AuxNs1362 p K n x c a)
    (hc : c ≤ c') : aux_sym_280.AuxNs1362 p K n x c' a :=
  of_witt_lem_48 hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
theorem aux_lem_13488 (c : ℝ) : aux_sym_280.AuxNs1362 p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

omit [CharP K p] in
theorem witt_alg_hom_lem_5 (w : WittVector p K) (c : ℕ) :
    aux_sym_280.AuxNs1362 p K n x c (WittVector.map (algebraMap K S) w) := fun j _ => by
  rw [WittVector.map_coeff]
  refine aux_sym_280.aux_lem_8859 p K n x ?_ (aux_sym_280.alg_hom_mem_lem_21 p K n x _)
  positivity

theorem aux_lem_12609 (hL : aux_sym_280.wittPrimeDef_11) (l : η) : aux_sym_280.AuxNs1362 p K n x ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l

theorem witt_lem_67 (hL : aux_sym_280.wittPrimeDef_11) (c : ℕ) (m : ℤ) :
    aux_sym_280.AuxNs1362 p K n x c (m : WittVector p S) :=
  of_witt_lem_48 hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

theorem of_witt_lem_13 (hL : aux_sym_280.wittPrimeDef_11) {c : ℕ} {a b : WittVector p S}
    (ha : aux_sym_280.AuxNs1362 p K n x c a)
    (hb : aux_sym_280.AuxNs1362 p K n x c b) : aux_sym_280.AuxNs1362 p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

theorem of_witt_lem_25 (hL : aux_sym_280.wittPrimeDef_11) {c c' : ℕ} {a b : WittVector p S}
    (ha : aux_sym_280.AuxNs1362 p K n x c a)
    (hb : aux_sym_280.AuxNs1362 p K n x c' b) : aux_sym_280.AuxNs1362 p K n x ((c + c' : ℕ) : ℝ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

theorem of_witt_lem_43 (hL : aux_sym_280.wittPrimeDef_11) {c : ℕ} {a : WittVector p S}
    (ha : aux_sym_280.AuxNs1362 p K n x c a) (m : ℕ) :
    aux_sym_280.AuxNs1362 p K n x ((m * c : ℕ) : ℝ) (a ^ m) := by
  induction m with
  | zero => simpa using witt_lem_67 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact of_witt_lem_25 hL ih ha

theorem sum_mem_of_finset_lem_37 (hL : aux_sym_280.wittPrimeDef_11) {c : ℕ} {α : Type} (s : Finset α) (f : α → WittVector p S)
    (h : ∀ i ∈ s, aux_sym_280.AuxNs1362 p K n x c (f i)) : aux_sym_280.AuxNs1362 p K n x c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_13488 (x := x) (K := K) (n := n) (c : ℝ)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact of_witt_lem_13 hL (h i (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod_mem_of_witt_finset_lem (hL : aux_sym_280.wittPrimeDef_11) {c : ℕ} {α : Type} (s : Finset α) (f : α → WittVector p S)
    (h : ∀ i ∈ s, aux_sym_280.AuxNs1362 p K n x c (f i)) :
        aux_sym_280.AuxNs1362 p K n x ((s.card * c : ℕ) : ℝ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_lem_67 hL (x := x) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    refine of_witt_lem_9 hL (of_witt_lem_25 hL (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) (le_of_eq ?_)
    rw [Finset.card_insert_of_notMem hi]
    ring

theorem witt_eval_of_mvpoly_lem_7 (hL : aux_sym_280.wittPrimeDef_11) {α : Type} (v : α → WittVector p S) {T g : ℕ}
    (aux_sym_6589 : ∀ i, aux_sym_280.AuxNs1362 p K n x T (v i)) (f : MvPolynomial α ℤ) (hf : f.totalDegree ≤ g) :
    aux_sym_280.AuxNs1362 p K n x ((g * T : ℕ) : ℝ) (eval₂Hom (Int.castRingHom (WittVector p S)) v f) := by
  classical
  rw [coe_eval₂Hom, eval₂_eq]
  refine sum_mem_of_finset_lem_37 hL _ _ fun d hd => ?_
  have aux_sym_8200 : ∀ s : Finset α,
      aux_sym_280.AuxNs1362 p K n x (((∑ i ∈ s, d i) * T : ℕ) : ℝ) (∏ i ∈ s, v i ^ d i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using witt_lem_67 hL (x := x) 0 1
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact of_witt_lem_9 hL (of_witt_lem_25 hL (of_witt_lem_43 hL (aux_sym_6589 i) (d i)) ih) (le_of_eq (by ring))
  have aux_sym_8921 : (∑ i ∈ d.support, d i) ≤ g := (le_totalDegree hd).trans hf
  refine of_witt_lem_9 hL (of_witt_lem_25 hL (witt_lem_67 hL 0 (f.coeff d)) (aux_sym_8200 d.support)) ?_
  rw [zero_add]
  exact Nat.mul_le_mul_right T aux_sym_8921

theorem of_witt_mvpoly_lem_24 (hL : aux_sym_280.wittPrimeDef_11) {α β : Type} (c : α → WittVector p S)
    (z : β → WittVector p S) {T g : ℕ}
    (hc : ∀ i, aux_sym_280.AuxNs1362 p K n x T (c i)) (hz : ∀ i, aux_sym_280.AuxNs1362 p K n x T (z i))
    (f : MvPolynomial (α ⊕ β) ℤ) (hf : f.totalDegree ≤ g) :
        aux_sym_280.AuxNs1362 p K n x ((g * T : ℕ) : ℝ) (aux_sym_636 c z f) :=
  witt_eval_of_mvpoly_lem_7 hL (Sum.elim c z) (fun i => by
      cases i with | inl i => exact hc i | inr i => exact hz i) f hf

omit [Fact p.Prime] [CharP K p] in
theorem coeff_mem_of_witt_lem_2 (hn : 0 < n) {c : ℕ} {a : WittVector p S} (h : aux_sym_280.AuxNs1362 p K n x c a) :
    a.coeff 0 ∈ aux_sym_280.submoduleDef_114 p K n x ((c : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  have h0 := h 0 hn
  rwa [zero_add, pow_one, mul_div_assoc] at h0

omit [CharP K p] in
theorem aux_sym_8037 {σ : Type} (f : σ → S) {q : ℝ} (hq : 0 ≤ q)
    (hf : ∀ v, f v ∈ aux_sym_280.submoduleDef_114 p K n x q)
    (P : MvPolynomial σ K) {D : ℕ} (hP : P.totalDegree ≤ D) :
        aeval f P ∈ aux_sym_280.submoduleDef_114 p K n x (D * q) := by
  refine aux_sym_280.aeval_mem_of_mvpoly_finsupp_lem p K n x f (fun _ => q) hf P fun d hd => ?_
  have h1 : ((d.sum fun _ e => e : ℕ) : ℝ) ≤ D := by exact_mod_cast (le_totalDegree hd).trans hP
  rw [Finsupp.weight_apply]
  calc (d.sum fun _ e => e • q) = ((d.sum fun _ e => e : ℕ) : ℝ) * q := by
        simp [Finsupp.sum, nsmul_eq_mul, Finset.sum_mul]
    _ ≤ D * q := by gcongr

end Laws

theorem coeff_of_mvpoly_lem_3 {p : ℕ} [Fact p.Prime] {α β R : Type} [CommRing R]
    (c : α → WittVector p R)
    (z : β → WittVector p R) (f : MvPolynomial (α ⊕ β) ℤ) :
    (aux_sym_636 c z f).coeff 0 = aux_sym_636 (fun i => (c i).coeff 0) (fun i => (z i).coeff 0) f := by
  have h : (WittVector.constantCoeff (p := p) (R := R)).comp (aux_sym_636 c z) =
      aux_sym_636 (fun i => (c i).coeff 0) (fun i => (z i).coeff 0) :=
    ringHom_ext (fun r => by simp [aux_sym_636]) fun i => by cases i <;> simp [aux_sym_636]
  exact DFunLike.congr_fun h f

theorem aux_le_lem_5544 {g n : ℕ} (hn : n ≤ g) :
    1 + n * (1 + (g + (1 + g * g))) ≤ (g + 2) ^ 8 ∧ g * (1 + n * (1 + (g + (1 + g * g)))) ≤
        (g + 2) ^ 8 ∧
      n * (g * (1 + n * (1 + (g + (1 + g * g)))) + (g + 2) ^ 3 * (1 + (1 + g * g))) ≤ (g + 2) ^ 8 ∧
      (g + 2) ^ 3 * (1 + (1 + g * g)) ≤ (g + 2) ^ 8 := by
  set M := g + 2 with hM
  have hM2 : 2 ≤ M := by omega
  have hT : 1 + n * (1 + (g + (1 + g * g))) ≤ M ^ 3 := by
    have h1 : n * (1 + (g + (1 + g * g))) ≤ g * (1 + (g + (1 + g * g))) := Nat.mul_le_mul_right _ hn
    have h2 : M ^ 3 = g * (1 + (g + (1 + g * g))) + 1 + (5 * g * g + 10 * g + 7) := by rw [hM]; ring
    omega
  have hB : 1 + (1 + g * g) ≤ M ^ 2 := by
    have h2 : M ^ 2 = 1 + (1 + g * g) + (4 * g + 2) := by rw [hM]; ring
    omega
  have h_step_3337 : g * (1 + n * (1 + (g + (1 + g * g)))) ≤ M ^ 4 := by
    calc _ ≤ M * M ^ 3 := Nat.mul_le_mul (by omega) hT
      _ = M ^ 4 := by ring
  have hmono : ∀ a b, a ≤ b → M ^ a ≤ M ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  have h5 : M ^ 3 * (1 + (1 + g * g)) ≤ M ^ 5 := by
    calc _ ≤ M ^ 3 * M ^ 2 := Nat.mul_le_mul_left _ hB
      _ = M ^ 5 := by ring
  refine ⟨hT.trans (hmono 3 8 (by norm_num)), h_step_3337.trans (hmono 4 8 (by norm_num)), ?_,
    h5.trans (hmono 5 8 (by norm_num))⟩
  calc _ ≤ M * (M ^ 5 + M ^ 5) := Nat.mul_le_mul (by omega)
        (Nat.add_le_add (h_step_3337.trans (hmono 4 5 (by norm_num))) h5)
    _ ≤ M * (M * M ^ 5) := Nat.mul_le_mul_left _
        (by rw [← two_mul]; exact Nat.mul_le_mul_right _ hM2)
    _ ≤ M ^ 8 := by rw [← mul_assoc, ← pow_two, ← pow_add]; exact hmono _ _ (by norm_num)

end AuxNs3082

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
  [Nonempty μ]

open AuxNs3082 in
theorem witt_of_prime_card_lem (hL : aux_sym_280.wittPrimeDef_11) (𝒜 : AuxNs5089 γ ι ζ φ μ κ) (n k g : ℕ) (den cof : μ → _)
    (num : μ → _) (hn : 0 < n) (hP : ∀ j, AuxNs5676 (𝒜.AuxNs334 j) (n * k) 0 (den j) (cof j) (num j))
    (hg : n + k + card φ + card μ ≤ g) (hsize : 𝒜.AuxNs32 g)
    (hb : ∀ j, aux_sym_388 g (den j) ∧ aux_sym_388 g (cof j) ∧ ∀ l, aux_sym_388 g (num j l))
    (p : ℕ) [Fact p.Prime] (c' : Option γ → AuxNs265 p) (c : γ → AuxNs265 p)
    (hc : ∀ a, c' (some a) = c' none * c a)
    (S : Type) [Field S] [Algebra (aux_sym_7932 p) S] [CharP S p]
    (X : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → WittVector p S)
    (E : WittVector p S) (hE : wittMvpolyRingHomDef p (aux_sym_7932 p) X
        (specialize c' (∏ j, rename (aux_sym_268 j) (den j))) * E = 1) :
    let cS : γ → WittVector p S := fun a => WittVector.map (algebraMap (aux_sym_7932 p) S) (c a)
    let y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S := fun o => o.elim E X
    ∃ (t : ι → WittVector p S) (aux_sym_9728 u : WittVector p S),
      (∀ l, X (.inl (some l)) = X (.inl none) * t l) ∧ aux_sym_636 cS t 𝒜.D * aux_sym_9728 = 1 ∧
      u * (WittVector.map (algebraMap (aux_sym_7932 p) S) (c' none) * X (.inl none)) ^ g = 1 ∧
      (∀ l, aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (t l)) ∧
      aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y (((g + 2) ^ 8 : ℕ) : ℝ) aux_sym_9728 ∧
          aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y (((g + 2) ^ 8 : ℕ) : ℝ) u ∧
      aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (aux_sym_636 cS t 𝒜.D) ∧
      (∀ j f, aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (aux_sym_636 cS t (𝒜.β j f))) ∧
      (∀ j f i, aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (aux_sym_636 cS t (𝒜.z j f i))) ∧
      ∀ j f, ∃ v ∈ aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y (((g + 2) ^ 8 : ℕ) : ℝ),
        v * (aux_sym_636 cS t (𝒜.β j f)).coeff 0 ^ p ^ (n - 1) = 1 := by
  intro cS y
  classical
  have hnle : n ≤ g := by omega
  have hμ : card μ ≤ g := by omega
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with h_step_34025
  have hq : 0 ≤ q := by positivity
  set B : ℕ := 1 + g * g with h_step_32497
  obtain ⟨h_step_8708, h_step_40699⟩ : ∃ f : Option γ → WittVector p S, ∀ o, f o =
      WittVector.map (algebraMap (aux_sym_7932 p) S) (c' o) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨h_step_15101, h_step_22776⟩ : ∃ f : μ → aux_sym_311 ι φ → WittVector p S, ∀ j w, f j w =
      X (Sum.map id (fun w => (j, w)) w) :=
    ⟨_, fun _ _ => rfl⟩
  have hx0 : ∀ j, h_step_15101 j (.inl none) = X (.inl none) := fun j => by rw [h_step_22776]; rfl
  have hxs : ∀ j l, h_step_15101 j (.inl (some l)) = X (.inl (some l)) := fun j l => by rw [h_step_22776]; rfl
  have h_step_13127 : ∀ a, h_step_8708 (some a) = h_step_8708 none * cS a := fun a => by rw [h_step_40699, h_step_40699, hc a, map_mul]
  have aux_sym_8200 : (∏ j, aux_sym_636 h_step_8708 (h_step_15101 j) (den j)) * E = 1 := by
    refine Eq.trans ?_ hE
    rw [aux_sym_5167.V.aux_sym_309.AuxNs6365.witt_alg_hom_of_mvpoly_lem_5, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [aux_sym_636, coe_eval₂Hom, eval₂_rename]
    congr 1
    funext a
    rcases a with a | a | a <;> simp [h_step_40699, h_step_22776, aux_sym_268]
  obtain ⟨h_step_22060, h_step_15687⟩ : ∃ f : μ → WittVector p S,
      ∀ j, f j = E * ∏ j' ∈ Finset.univ.erase j, aux_sym_636 h_step_8708 (h_step_15101 j') (den j') := ⟨_, fun _ => rfl⟩
  have h_step_4186 : ∀ j, aux_sym_636 h_step_8708 (h_step_15101 j) (den j) * h_step_22060 j = 1 := fun j => by
    rw [h_step_15687]
    refine Eq.trans ?_ aux_sym_8200
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    ring
  have hdu : ∀ j, IsUnit (aux_sym_636 h_step_8708 (h_step_15101 j) (den j)) := fun j => isUnit_of_dvd_one ⟨_, (h_step_4186 j).symm⟩
  obtain ⟨aux_sym_3336⟩ := ‹Nonempty μ›
  obtain ⟨hcu, hxu⟩ := ((hP aux_sym_3336) (WittVector p S) h_step_8708 (h_step_15101 aux_sym_3336)).1 (hdu aux_sym_3336)
  rw [hx0] at hxu
  obtain ⟨aux_sym_9982, hix⟩ := hxu.exists_right_inv
  obtain ⟨t, h_step_26333⟩ : ∃ f : ι → WittVector p S, ∀ l, f l = X (.inl (some l)) * aux_sym_9982 :=
      ⟨_, fun _ => rfl⟩
  have ht : ∀ l, X (.inl (some l)) = X (.inl none) * t l := fun l => by
    rw [h_step_26333, mul_left_comm, hix, mul_one]
  have aux_sym_5102 : ∀ (R : Type) [CommRing R] (c : γ → R) (t : ι → R) j,
      mvpolyPolyEvalDef_14 c t 0 (𝒜.AuxNs334 j).W = 0 := by
    intros; simp [AuxNs5089.AuxNs334, mvpolyPolyEvalDef_14]
  have h_step_49430 : ∀ j (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : aux_sym_311 ι φ → R)
      (t : ι → R),
      (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      IsUnit (aux_sym_636 c' x (den j)) → IsUnit (aux_sym_636 c t 𝒜.D) ∧ ∀ f,
          IsUnit (aux_sym_636 c t (𝒜.β j f)) := by
    intro j R _ c' c x t hc hx h
    have h1 := (((hP j) R c' x).2 c t 0 hc hx (aux_sym_5102 R c t j)).1.1 h
    refine ⟨h1.2.2.1, fun f => ?_⟩
    simpa [AuxNs5089.AuxNs334, mvpolyPolyEvalDef_14] using h1.2.2.2.1 f
  have hxj : ∀ j l, h_step_15101 j (.inl (some l)) = h_step_15101 j (.inl none) * t l := fun j l => by
    rw [hxs, hx0]; exact ht l
  have h_step_32482 : IsUnit (aux_sym_636 cS t 𝒜.D) := (h_step_49430 aux_sym_3336 _ h_step_8708 cS (h_step_15101 aux_sym_3336) t h_step_13127 (hxj aux_sym_3336) (hdu aux_sym_3336)).1
  obtain ⟨aux_sym_9728, h_step_10826⟩ := h_step_32482.exists_right_inv
  have hc0 : (c' none).coeff 0 ≠ 0 := by
    intro h0
    apply (hcu.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero
    change (h_step_8708 none).coeff 0 = 0
    rw [h_step_40699, WittVector.map_coeff, h0, map_zero]
  obtain ⟨aux_sym_10120, hic⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero _ hc0).exists_right_inv
  have h_step_27295 : h_step_8708 none * WittVector.map (algebraMap (aux_sym_7932 p) S) aux_sym_10120 = 1 := by
    rw [h_step_40699, ← map_mul, hic, map_one]
  have h_step_20085 : ∀ v, aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y ((1 : ℕ) : ℝ) (X v) := fun v => aux_lem_12609 hL (some v)
  have h_step_39188 : aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y ((1 : ℕ) : ℝ) E := aux_lem_12609 hL none
  have h_step_977 : ∀ j, aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y (B : ℝ) (h_step_22060 j) := fun j => by
    rw [h_step_15687]
    have hf : ∀ j' ∈ Finset.univ.erase j,
        aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y ((g * 1 : ℕ) : ℝ) (aux_sym_636 h_step_8708 (h_step_15101 j') (den j')) :=
      fun j' _ => of_witt_mvpoly_lem_24 hL h_step_8708 (h_step_15101 j') (fun o => by rw [h_step_40699]; exact witt_alg_hom_lem_5 _ 1)
        (fun w => by rw [h_step_22776]; exact h_step_20085 _) (den j') (hb j').1.1
    refine of_witt_lem_9 hL (of_witt_lem_25 hL h_step_39188 (prod_mem_of_witt_finset_lem hL _ _ hf)) ?_
    have hcard : (Finset.univ.erase j).card ≤ g :=
      Finset.card_erase_le.trans (by rw [Finset.card_univ]; exact hμ)
    rw [mul_one]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right g hcard) 1
  have key : ∀ j (P : MvPolynomial (γ ⊕ ι) ℤ), aux_sym_388 g P →
      (∀ (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : aux_sym_311 ι φ → R) (t : ι → R),
        (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        IsUnit (aux_sym_636 c' x (den j)) → IsUnit (aux_sym_636 c t P)) →
      aux_sym_9982.coeff 0 ∈ aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y (((g + B : ℕ) : ℝ) * q) ∧
      ∃ b ∈ aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y ((((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * q),
        (aux_sym_636 cS t P).coeff 0 * b = 1 := by
    intro j P hPb h_step_32599
    obtain ⟨v, w, m, aux_sym_6589, hw, hm, hS⟩ := mvpoly_alg_hom_le_lem_7 (den j) P (hb j).1 hPb
      (fun R _ c' x h => (((hP j) R c' x).1 h).2) h_step_32599 (fun o => (c' o).coeff 0)
          (fun a => (c a).coeff 0)
      (fun a => by rw [hc a]; exact WittVector.mul_coeff_zero _ _)
    obtain ⟨aux_sym_7898, hxb⟩ : ∃ f : aux_sym_311 ι φ → S, ∀ w, f w = (h_step_15101 j w).coeff 0 := ⟨_, fun _ => rfl⟩
    have hden : aux_sym_636 (fun o => algebraMap (aux_sym_7932 p) S ((c' o).coeff 0)) aux_sym_7898 (den j) *
        (h_step_22060 j).coeff 0 = 1 := by
      have h1 := congrArg (fun a : WittVector p S => a.coeff 0) (h_step_4186 j)
      simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero, coeff_of_mvpoly_lem_3] at h1
      have h_step_39290 : (fun i => (h_step_8708 i).coeff 0) = fun o => algebraMap (aux_sym_7932 p) S ((c' o).coeff 0) :=
        funext fun o => by rw [h_step_40699, WittVector.map_coeff]
      have h_step_16346 : (fun i => (h_step_15101 j i).coeff 0) = aux_sym_7898 := funext fun w => (hxb w).symm
      rw [h_step_39290, h_step_16346] at h1
      exact h1
    obtain ⟨h0, h1⟩ := hS S aux_sym_7898 ((h_step_22060 j).coeff 0) hden
    have h_step_26228 : aux_sym_7898 (.inl none) * aux_sym_9982.coeff 0 = 1 := by
      have h2 := congrArg (fun a : WittVector p S => a.coeff 0) hix
      simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h2
      rw [hxb, hx0]
      exact h2
    have heq : aux_sym_9982.coeff 0 = aeval aux_sym_7898 v * (h_step_22060 j).coeff 0 :=
      mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h0) (h_step_26228.trans h0.symm)
    have h_step_43827 : ∀ w, aux_sym_7898 w ∈ aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y (((1 : ℕ) : ℝ) * q) := fun w => by
      rw [hxb, h_step_22776]; exact coeff_mem_of_witt_lem_2 hn (h_step_20085 _)
    have aux_sym_1386 : 0 ≤ ((1 : ℕ) : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq
    have aux_sym_10470 : (h_step_22060 j).coeff 0 ∈ aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y ((B : ℝ) * q) :=
        coeff_mem_of_witt_lem_2 hn (h_step_977 j)
    have h_step_36671 := aux_sym_8037 aux_sym_7898 aux_sym_1386 h_step_43827 v aux_sym_6589
    constructor
    · rw [heq]
      refine aux_sym_280.aux_lem_8859 p (aux_sym_7932 p) n y (le_of_eq ?_)
          (aux_sym_280.aux_mem_lem_1003 p (aux_sym_7932 p) n y h_step_36671 aux_sym_10470)
      push_cast; ring
    · refine ⟨aeval aux_sym_7898 w * (h_step_22060 j).coeff 0 ^ m, ?_, ?_⟩
      · have h_step_53232 := aux_sym_8037 aux_sym_7898 aux_sym_1386 h_step_43827 w hw
        have hem := aux_sym_280.aux_lem_4412 p (aux_sym_7932 p) n y aux_sym_10470 m
        refine aux_sym_280.aux_lem_8859 p (aux_sym_7932 p) n y ?_ (aux_sym_280.aux_mem_lem_1003 p (aux_sym_7932 p) n y h_step_53232 hem)
        have hm' : (m : ℝ) ≤ ((g + 2 : ℕ) : ℝ) ^ 3 := by exact_mod_cast hm
        have h_step_22959 : 0 ≤ (B : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq
        have := mul_le_mul_of_nonneg_right hm' h_step_22959
        push_cast at this ⊢
        nlinarith
      · have aux_sym_9449 : (fun l => (t l).coeff 0) = fun l =>
            aux_sym_7898 (.inl (some l)) * (aeval aux_sym_7898 v * (h_step_22060 j).coeff 0) := by
          funext l
          rw [h_step_26333, WittVector.mul_coeff_zero, heq, hxb, hxs]
        have h_step_39594 : (fun i => (cS i).coeff 0) = fun a => algebraMap (aux_sym_7932 p) S ((c a).coeff 0) :=
          funext fun a => WittVector.map_coeff _ _ _
        rw [coeff_of_mvpoly_lem_3, aux_sym_9449, h_step_39594]
        exact h1
  obtain ⟨h_step_52478, -⟩ := key aux_sym_3336 𝒜.D hsize.1 fun R _ c' c x t hc hx h => (h_step_49430 aux_sym_3336 R c' c x t hc hx h).1
  have h_step_9785 : aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y ((n * (1 + (g + B)) : ℕ) : ℝ) aux_sym_9982 :=
    of_witt_prime_lem hL y (c := 1) (c₀ := g + B) (h_step_20085 (.inl none))
        (by rw [mul_div_assoc]; exact h_step_52478) hix
  have htS : ∀ l, aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y ((1 + n * (1 + (g + B)) : ℕ) : ℝ) (t l) := fun l => by
    rw [h_step_26333]; exact of_witt_lem_25 hL (h_step_20085 _) h_step_9785
  have h_step_27226 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, P.totalDegree ≤ g →
      aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y ((g * (1 + n * (1 + (g + B))) : ℕ) : ℝ) (aux_sym_636 cS t P) :=
          fun P hP =>
    of_witt_mvpoly_lem_24 hL cS t (fun a => witt_alg_hom_lem_5 (c a) _) htS P hP
  obtain ⟨-, aux_sym_879, h_step_34884, h_step_12179⟩ := key aux_sym_3336 𝒜.D hsize.1 fun R _ c' c x t hc hx h =>
      (h_step_49430 aux_sym_3336 R c' c x t hc hx h).1
  have h_step_34447 : aux_sym_9728.coeff 0 = aux_sym_879 := by
    have h2 := congrArg (fun a : WittVector p S => a.coeff 0) h_step_10826
    simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h2
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h_step_12179) (h2.trans h_step_12179.symm)
  have h_step_29920 := of_witt_prime_lem hL y (c := g * (1 + n * (1 + (g + B))))
      (c₀ := (g + 2) ^ 3 * (1 + B))
    (h_step_27226 𝒜.D hsize.1.1) (by rw [mul_div_assoc, h_step_34447]; exact h_step_34884) h_step_10826
  have h_step_9040 := aux_le_lem_5544 hnle
  have hpq : (p : ℝ) ^ (n - 1) * q = 1 := by
    rw [h_step_34025, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  refine ⟨t, aux_sym_9728, (WittVector.map (algebraMap (aux_sym_7932 p) S) aux_sym_10120 * aux_sym_9982) ^ g, ht, h_step_10826, ?_, fun l => ?_,
      ?_, ?_, ?_,
    fun j f => ?_, fun j f i => ?_, fun j f => ?_⟩
  · have h3 : WittVector.map (algebraMap (aux_sym_7932 p) S) aux_sym_10120 * aux_sym_9982 * (h_step_8708 none * X (.inl none)) = 1 := by
      rw [show WittVector.map (algebraMap (aux_sym_7932 p) S) aux_sym_10120 * aux_sym_9982 * (h_step_8708 none * X (.inl none)) =
        (h_step_8708 none * WittVector.map (algebraMap (aux_sym_7932 p) S) aux_sym_10120) * (X (.inl none) * aux_sym_9982) by
          ring, h_step_27295, hix, one_mul]
    rw [← mul_pow, ← h_step_40699, h3, one_pow]
  · exact of_witt_lem_9 hL (htS l) h_step_9040.1
  · exact of_witt_lem_9 hL h_step_29920 h_step_9040.2.2.1
  · refine of_witt_lem_9 hL (of_witt_lem_43 hL (of_witt_lem_25 hL (witt_alg_hom_lem_5 aux_sym_10120 0) h_step_9785) g) ?_
    rw [zero_add]
    exact (Nat.mul_le_mul_left g (Nat.le_add_left _ 1)).trans h_step_9040.2.1
  · exact of_witt_lem_9 hL (h_step_27226 𝒜.D hsize.1.1) h_step_9040.2.1
  · exact of_witt_lem_9 hL (h_step_27226 _ (hsize.2.2.1 j f).1) h_step_9040.2.1
  · exact of_witt_lem_9 hL (h_step_27226 _ (hsize.2.1 j f i).1) h_step_9040.2.1
  · obtain ⟨-, b, h_step_23559, hb1⟩ := key j (𝒜.β j f) (hsize.2.2.1 j f)
      fun R _ c' c x t hc hx h => (h_step_49430 j R c' c x t hc hx h).2 f
    refine ⟨b ^ p ^ (n - 1), ?_, by rw [← mul_pow, mul_comm, hb1, one_pow]⟩
    refine aux_sym_280.aux_lem_8859 p (aux_sym_7932 p) n y ?_ (aux_sym_280.aux_lem_4412 p (aux_sym_7932 p) n y h_step_23559 (p ^ (n - 1)))
    calc (((p ^ (n - 1) : ℕ) : ℝ) * ((((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * q))
        = (((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * ((p : ℝ) ^ (n - 1) * q) := by push_cast; ring
      _ = (((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) := by rw [hpq, mul_one]
      _ ≤ (((g + 2) ^ 8 : ℕ) : ℝ) := Nat.cast_le.2 h_step_9040.2.2.2

end aux_sym_5167.AuxNs1036
