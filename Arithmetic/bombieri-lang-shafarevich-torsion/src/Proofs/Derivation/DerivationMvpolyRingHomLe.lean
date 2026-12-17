import Proofs.General.AuxDefs4

noncomputable section

open MvPolynomial Filter aux_sym_4033

namespace aux_sym_7646.DerivationMvpolyNs27

section aux_sym_2268
variable {F : Type} [Field F] {v : AbsoluteValue F ℝ} (h : IsNonarchimedean v)
include h

theorem sum_le_of_finset_lem_3 {α : Type} (s : Finset α) (f : α → F) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i ∈ s, v (f i) ≤ C) :
    v (∑ i ∈ s, f i) ≤ C :=
  Finset.sum_induction f (fun y => v y ≤ C) (fun a b ha hb => (h a b).trans (max_le ha hb)) (by simpa using hC) hf

theorem aux_le_lem_10200 (n : ℕ) : v n ≤ 1 := by
  simpa using sum_le_of_finset_lem_3 h (Finset.range n) (fun _ => (1 : F)) zero_le_one fun _ _ => by simp

theorem aux_le_lem_8456 {a b : ℕ} (e : a ∣ b) : v b ≤ v a := by
  obtain ⟨c, rfl⟩ := e
  rw [Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (v.nonneg _) (aux_le_lem_10200 h c)

theorem aux_le_lem_3415 [CharZero F] (c : ℚ) : v c.den * v c ≤ 1 := by
  have : (c.den : F) * c = c.num := by exact_mod_cast Rat.den_mul_eq_num c
  rw [← map_mul, this]
  obtain ⟨n, e | e⟩ := c.num.eq_nat_or_neg <;> rw [e] <;> simpa using aux_le_lem_10200 h n

end aux_sym_2268

theorem AuxNs334 (hz : finsetDef_181) (hp : AuxNs2209) {K J : Type} [Field K] [CharZero K] (T : J → Finset K) (S : Finset K)
    (h : ∀ O : ValuationSubring K, Over ℚ O → (S : Set K) ⊆ O → ∃ j, (T j : Set K) ⊆ O) :
    ∃ (s : Finset J) (M : ℕ) (H : Finset K), 0 < M ∧ ∀ (B : Subalgebra ℚ K) (F : Type) [Field F] [CharZero F]
      (φ : B →+* F) (ev : K → F) (v : AbsoluteValue F ℝ), (∀ u : B, ev u = φ u) → (∀ y ∈ H, y ∈ B) →
      (∀ y ∈ S, v (ev y) ≤ 1) → ((∀ c : ℚ, v c = |(c : ℝ)|) → ∃ j ∈ s, ∀ y ∈ T j, y ∈ B → v (ev y) ≤ M) ∧
        (IsNonarchimedean v → ∃ j ∈ s, ∀ y ∈ T j, y ∈ B → v M * v (ev y) ≤ 1) := by
  obtain ⟨s, hs⟩ := hz K J (Set.range (algebraMap ℚ K) ∪ S) (fun j => T j) (fun j => (T j).finite_toSet) fun O hO =>
    h O (fun a => hO (.inl ⟨a, rfl⟩)) fun y hy => hO (.inr hy)
  obtain ⟨c, e, H, hH⟩ := hp ℚ K s S (fun j => T j) fun O o hO => by
    obtain ⟨j, hj, q⟩ := hs O (Set.union_subset (Set.range_subset_iff.2 o) hO)
    exact ⟨⟨j, hj⟩, q⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (∑ y ∈ c, |(y : ℝ)|)
  have d0 : 0 < ∏ y ∈ c, y.den := Finset.prod_pos fun y _ => y.pos
  have aux_sym_3308 : ∀ y ∈ c, y.den ∣ ∏ y ∈ c, y.den := fun y hy => Finset.dvd_prod_of_mem _ hy
  generalize ∏ y ∈ c, y.den = d at d0 aux_sym_3308
  refine ⟨s, (e + 1) * (n + 1) ^ e * d ^ e, H, by positivity, fun B F _ _ φ ev v aux_sym_398 hB hS => ?_⟩
  have rc : ∀ y : ℚ, φ (algebraMap ℚ B y) = y := fun y => eq_ratCast (φ.comp (algebraMap ℚ B)) y
  have hS' : ∀ R : ℝ, 1 ≤ R → ∀ y : B, (y : K) ∈ S → v (φ y) ≤ R := fun R hR y hy => by
    rw [← aux_sym_398]; exact (hS _ hy).trans hR
  refine ⟨fun ha => ?_, fun aux_sym_2268 => ?_⟩
  · have r1 : (1 : ℝ) ≤ n + 1 := le_add_of_nonneg_left n.cast_nonneg
    obtain ⟨j, hj⟩ := (hH B F φ v (n + 1) hB r1 (fun y hy => by
      rw [rc, ha]
      exact ((Finset.single_le_sum (f := fun y : ℚ => |(y : ℝ)|) (fun _ _ => abs_nonneg _) hy).trans hn).trans
        (le_add_of_nonneg_right zero_le_one)) (hS' _ r1)).1
    refine ⟨j, j.2, fun y hy b => ((congrArg v (aux_sym_398 ⟨y, b⟩)).trans_le (hj ⟨y, b⟩ hy)).trans ?_⟩
    have : e * (n + 1) ^ e ≤ (e + 1) * (n + 1) ^ e * d ^ e :=
      (Nat.mul_le_mul_right _ e.le_succ).trans (Nat.le_mul_of_pos_right _ (pow_pos d0 e))
    exact_mod_cast this
  · have v0 : 0 < v d := v.pos (Nat.cast_ne_zero.2 d0.ne')
    have r1 : (1 : ℝ) ≤ (v d)⁻¹ := (one_le_inv₀ v0).2 (aux_le_lem_10200 aux_sym_2268 d)
    obtain ⟨j, hj⟩ := (hH B F φ v (v d)⁻¹ hB r1 (fun y hy => by
      rw [rc, inv_eq_one_div, le_div_iff₀' v0]
      exact (mul_le_mul_of_nonneg_right (aux_le_lem_8456 aux_sym_2268 (aux_sym_3308 y hy)) (v.nonneg _)).trans (aux_le_lem_3415 aux_sym_2268 y)) (hS' _ r1)).2 aux_sym_2268
    refine ⟨j, j.2, fun y hy b => (mul_le_mul (aux_le_lem_8456 aux_sym_2268 (Dvd.intro_left _ rfl))
      ((congrArg v (aux_sym_398 ⟨y, b⟩)).trans_le (hj ⟨y, b⟩ hy)) (v.nonneg _) (v.nonneg _)).trans_eq ?_⟩
    rw [Nat.cast_pow, map_pow, ← mul_pow, mul_inv_cancel₀ v0.ne', one_pow]

theorem sum_prod_lem_15 {F : Type} [CommRing F] {m p q : ℕ} (π : (Fin m → Fin p) → F) (t : Fin p → Fin q → F)
    (L : Fin m → Fin q → F) : aux_decl_828 π (fun i b => ∑ l, t b l * L i l) =
      ∑ I : Fin m → Fin q, (∏ i, L i (I i)) * aux_decl_828 π fun i b => t b (I i) := by
  simp only [aux_decl_828, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {K : Type} [Field K] [CharZero K]

theorem aeval_mem_of_mvpoly_lem_28 {σ ι : Type} [SetLike σ K] [SubringClass σ K] (S : σ) (h0 : ∀ a : ℚ, algebraMap ℚ K a ∈ S) {x : ι → K}
    (hx : ∀ i, x i ∈ S) (P : MvPolynomial ι ℚ) : aeval x P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact h0 a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hx i)

structure aux_sym_2504 {p : ℕ} (τ : Fin p → K) where
  q : ℕ
  z : Fin q → K
  t : Fin p → Fin q → K
  nz : ∀ i, z i ≠ 0
  aux_sym_1508 : ∀ (D : Derivation ℚ K K) (a : Fin p), D (τ a) = ∑ i, t a i * (D (z i) / z i)

def aux_sym_2504.g {p m : ℕ} {τ : Fin p → K} (f : aux_sym_2504 τ) (π : (Fin m → Fin p) → K) (w : Fin (p + 1) × (Fin m → Fin f.q)) : K :=
  aux_sym_62 τ w.1 * aux_decl_828 π fun s a => f.t a (w.2 s)

section ev
variable {B : Subalgebra ℚ K} {F : Type} [Field F] {φ : B →+* F} {ev : K → F} (aux_sym_398 : ∀ u : B, ev u = φ u)
include aux_sym_398

theorem aux_sym_3137 {a b : K} (ha : a ∈ B) (hb : b ∈ B) : ev (a * b) = ev a * ev b :=
  (aux_sym_398 (⟨a, ha⟩ * ⟨b, hb⟩)).trans ((map_mul φ _ _).trans (by rw [← aux_sym_398, ← aux_sym_398]))

theorem aux_sym_3258 {a b : K} (ha : a ∈ B) (hb : b ∈ B) : ev (a + b) = ev a + ev b :=
  (aux_sym_398 (⟨a, ha⟩ + ⟨b, hb⟩)).trans ((map_add φ _ _).trans (by rw [← aux_sym_398, ← aux_sym_398]))

theorem aux_eq_lem_1141 {a : K} (ha : a ∈ B) (hb : a⁻¹ ∈ B) (a0 : a ≠ 0) : ev a⁻¹ * ev a = 1 := by
  rw [← aux_sym_3137 aux_sym_398 hb ha, inv_mul_cancel₀ a0]
  exact (aux_sym_398 1).trans (map_one φ)

theorem aux_lem_26996 {α : Type} [Fintype α] {f : α → K} (h : ∀ i, f i ∈ B) : ev (∑ i, f i) = ∑ i, ev (f i) := by
  have e : ((∑ i, (⟨f i, h i⟩ : B) : B) : K) = ∑ i, f i := map_sum B.val (fun i => (⟨f i, h i⟩ : B)) Finset.univ
  rw [← e, aux_sym_398, map_sum]
  exact Finset.sum_congr rfl fun i _ => (aux_sym_398 ⟨f i, h i⟩).symm

theorem prod_eq_lem_50 {α : Type} [Fintype α] {f : α → K} (h : ∀ i, f i ∈ B) : ev (∏ i, f i) = ∏ i, ev (f i) := by
  have e : ((∏ i, (⟨f i, h i⟩ : B) : B) : K) = ∏ i, f i := map_prod B.val (fun i => (⟨f i, h i⟩ : B)) Finset.univ
  rw [← e, aux_sym_398, map_prod]
  exact Finset.prod_congr rfl fun i _ => (aux_sym_398 ⟨f i, h i⟩).symm

theorem aeval_eq_of_mvpoly_lem_224 [CharZero F] {ι : Type} {x : ι → K} (hx : ∀ i, x i ∈ B) (P : MvPolynomial ι ℚ) :
    aeval (ev ∘ x) P = ev (aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    exact ((aux_sym_398 (algebraMap ℚ B a)).trans (eq_ratCast (φ.comp (algebraMap ℚ B)) a)).symm
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, aux_sym_3258 aux_sym_398 (aeval_mem_of_mvpoly_lem_28 B B.algebraMap_mem hx p) (aeval_mem_of_mvpoly_lem_28 B B.algebraMap_mem hx q)]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, aeval_X, aeval_X, aux_sym_3137 aux_sym_398 (aeval_mem_of_mvpoly_lem_28 B B.algebraMap_mem hx p) (hx i)]; rfl

theorem aux_decl_412 {p m : ℕ} {τ : Fin p → K} (f : aux_sym_2504 τ) (π : (Fin m → Fin p) → K) {σ : Type} [Fintype σ]
    (δ : σ → Derivation ℚ K K) (t : Fin m → σ → F) (a : Fin (p + 1)) (h1 : aux_sym_62 τ a ∈ B) (hπ : ∀ I, π I ∈ B)
    (ht : ∀ b l, f.t b l ∈ B) (hz : ∀ l, f.z l ∈ B ∧ (f.z l)⁻¹ ∈ B ∧ ∀ c, δ c (f.z l) ∈ B) :
    (∀ I, f.g π (a, I) ∈ B) ∧ ev (aux_sym_62 τ a) * aux_decl_828 (ev ∘ π) (fun i b => ∑ c, t i c * ev (δ c (τ b))) =
      ∑ I : Fin m → Fin f.q, (∏ i, (∑ c, t i c * ev (δ c (f.z (I i)))) / ev (f.z (I i))) * ev (f.g π (a, I)) := by
  have m1 : ∀ (I : Fin m → Fin f.q) (J : Fin m → Fin p), π J * ∏ i, f.t (J i) (I i) ∈ B := fun I J =>
    mul_mem (hπ J) (prod_mem fun i _ => ht _ _)
  have aux_sym_1112 : ∀ I : Fin m → Fin f.q, (aux_decl_828 π fun s b => f.t b (I s)) ∈ B := fun I => sum_mem fun J _ => m1 I J
  refine ⟨fun I => mul_mem h1 (aux_sym_1112 I), ?_⟩
  have e0 : ∀ b c, ev (δ c (τ b)) = ∑ l, ev (f.t b l) * (ev (δ c (f.z l)) * (ev (f.z l))⁻¹) := fun b c => by
    simp only [f.aux_sym_1508, div_eq_mul_inv]
    rw [aux_lem_26996 aux_sym_398 fun l => mul_mem (ht b l) (mul_mem ((hz l).2.2 c) (hz l).2.1)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aux_sym_3137 aux_sym_398 (ht b l) (mul_mem ((hz l).2.2 c) (hz l).2.1), aux_sym_3137 aux_sym_398 ((hz l).2.2 c) (hz l).2.1,
      eq_inv_of_mul_eq_one_left (aux_eq_lem_1141 aux_sym_398 (hz l).1 (hz l).2.1 (f.nz l))]
  have e1 : ∀ i b, ∑ c, t i c * ev (δ c (τ b)) =
      ∑ l, ev (f.t b l) * ((∑ c, t i c * ev (δ c (f.z l))) / ev (f.z l)) := fun i b => by
    simp only [e0, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∀ I, ev (f.g π (a, I)) = ev (aux_sym_62 τ a) * aux_decl_828 (ev ∘ π) fun s b => ev (f.t b (I s)) := fun I => by
    refine (aux_sym_3137 aux_sym_398 h1 (aux_sym_1112 I)).trans (congrArg _ ((aux_lem_26996 aux_sym_398 (m1 I)).trans (Finset.sum_congr rfl fun J _ => ?_)))
    rw [aux_sym_3137 aux_sym_398 (hπ J) (prod_mem fun i _ => ht _ _), prod_eq_lem_50 aux_sym_398 fun i => ht _ _]; rfl
  simp only [e1, e2]
  rw [sum_prod_lem_15 (ev ∘ π) (fun b l => ev (f.t b l)) fun i l => (∑ c, t i c * ev (δ c (f.z l))) / ev (f.z l), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end ev

theorem prod_lem_108 {F : Type} [Field F] (v : AbsoluteValue F ℝ) {m : ℕ} (y : Fin m → F) {Λ : ℝ} (h : ∀ i, v (y i) ≤ Λ) :
    v (∏ i, y i) ≤ Λ ^ m := by
  rw [map_prod]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => v.nonneg (y i)) fun i _ => h i

end aux_sym_7646.DerivationMvpolyNs27

namespace aux_sym_7646
open DerivationMvpolyNs27

theorem aux_lem_25139 : AuxStruct3 → AuxNs2209 → auxDef_6399 := by
  intro o hp K ι _ _ _ s p m x ψ τ π _ _ _ hF σ _ δ
  classical
  let T₀ : aux_sym_2504 τ → Finset K := fun f => Finset.univ.image (f.g π)
  let T₁ : aux_sym_2504 τ → Finset K := fun f => T₀ f ∪ Finset.univ.image f.z ∪ Finset.univ.image fun l => (f.z l)⁻¹
  obtain ⟨s₀, M₀, H₀, M0, c₀⟩ := AuxNs334 o.fld_2861 hp T₀ ∅ fun O hO _ => by
    obtain ⟨q, z, t, a, b, c⟩ := hF O hO
    refine ⟨⟨q, z, t, fun i => (a i).1, b⟩, fun y hy => ?_⟩
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact c w.1 w.2
  choose s₁ M₁ H₁ aux_sym_1090 c₁ using fun l : {l // aeval x (ψ l) ≠ 0} =>
    AuxNs334 o.fld_2861 hp T₁ (insert (aeval x (ψ l))⁻¹ (Finset.univ.image x)) fun O hO hS => by
      obtain ⟨q, z, t, a, b, c⟩ := hF O hO
      have hx : ∀ i, x i ∈ O := fun i => hS (by simp)
      have aux_sym_7635 := (O.valuation_le_one_iff _).2 (hS (Finset.mem_insert_self _ _))
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 l.2))] at aux_sym_7635
      have u := fun i => (a i).2 ⟨hx, l, le_antisymm ((O.valuation_le_one_iff _).2 (aeval_mem_of_mvpoly_lem_28 O hO hx _)) aux_sym_7635⟩
      refine ⟨⟨q, z, t, fun i => (a i).1, b⟩, fun y hy => ?_⟩
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with hy | hy
      · rcases Finset.mem_union.1 hy with hy | hy <;> obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hy
        · exact c w.1 w.2
        · exact (O.valuation_le_one_iff _).1 (u w).le
      · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hy
        exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, u w, inv_one])
  let S := s₀ ∪ Finset.univ.biUnion s₁
  let Z := S.biUnion fun f => Finset.univ.image f.z
  have e1 : ∀ y, ∀ᶠ T : Finset K in atTop, y ∈ T := fun y =>
    (eventually_ge_atTop {y}).mono fun T h => Finset.singleton_subset_iff.1 h
  obtain ⟨T, t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739, aux_sym_7625, aux_sym_1493⟩ : ∃ T : Finset K, (∀ y ∈ H₀, y ∈ T) ∧ (∀ l, ∀ y ∈ H₁ l, y ∈ T) ∧ (∀ i, x i ∈ T) ∧
      (∀ l, (aeval x (ψ l))⁻¹ ∈ T) ∧ (∀ a, aux_sym_62 τ a ∈ T) ∧ (∀ I, π I ∈ T) ∧ ∀ f ∈ S, (∀ b l, f.t b l ∈ T) ∧
        ∀ l, f.z l ∈ T ∧ (f.z l)⁻¹ ∈ T ∧ ∀ c, δ c (f.z l) ∈ T := by
    refine Eventually.exists (f := atTop) ?_
    simp only [eventually_and, eventually_all, eventually_all_finset, e1, implies_true, and_self]
  have P0 : 0 < ∏ l, M₁ l := Finset.prod_pos fun l _ => aux_sym_1090 l
  refine ⟨Z.card, (∑ f ∈ s₀, f.q + 1) ^ m * M₀ * ∏ l, M₁ l, fun l => Z.equivFin.symm l, T, by positivity, fun l => ?_,
    fun B F _ _ φ ev v t a hT aux_sym_398 => ?_⟩
  · obtain ⟨f, -, hf⟩ := Finset.mem_biUnion.1 (Z.equivFin.symm l).2
    obtain ⟨w, -, e⟩ := Finset.mem_image.1 hf
    exact fun h => f.nz w (e.trans h)
  intro val aux_sym_6360
  have aux_sym_10578 : ∀ f ∈ S, ∀ l, ∃ l', (Z.equivFin.symm l' : K) = f.z l := fun f hf l =>
    ⟨Z.equivFin ⟨f.z l, Finset.mem_biUnion.2 ⟨f, hf, by simp⟩⟩, by simp⟩
  have ex := fun f (hf : f ∈ S) => aux_decl_412 aux_sym_398 f π δ t a (hT (aux_sym_9739 a)) (fun I => hT (aux_sym_7625 I)) (fun b l => hT ((aux_sym_1493 f hf).1 b l))
    fun l => ⟨hT ((aux_sym_1493 f hf).2 l).1, hT ((aux_sym_1493 f hf).2 l).2.1, fun c => hT (((aux_sym_1493 f hf).2 l).2.2 c)⟩
  have aux_sym_6713 : ∀ f I, f.g π (a, I) ∈ T₀ f := fun f I => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨fun Λ hΛ hl => ?_, fun aux_sym_2268 v1 hx ⟨l, hl⟩ hz => ?_⟩
  · obtain ⟨ar, aux_sym_10648⟩ := c₀ B F φ ev v aux_sym_398 (fun y hy => hT (t1 y hy)) (by simp)
    have pr : ∀ f ∈ S, ∀ I : Fin m → Fin f.q,
        v (∏ i, (∑ c, t i c * ev (δ c (f.z (I i)))) / ev (f.z (I i))) ≤ Λ ^ m := fun f hf I => prod_lem_108 v _ fun i => by
      obtain ⟨l', e⟩ := aux_sym_10578 f hf (I i)
      rw [← e]; exact hl i l'
    have h_step_25883 : 0 ≤ Λ ^ m := pow_nonneg (zero_le_one.trans hΛ) m
    refine ⟨fun ha => ?_, fun aux_sym_2268 => ?_⟩
    · obtain ⟨f, hf, b⟩ := ar ha
      have hf' : f ∈ S := Finset.mem_union_left _ hf
      refine (congrArg v (ex f hf').2).trans_le ((v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Λ ^ m * M₀) fun I _ => ?_).trans ?_))
      · rw [map_mul]
        exact mul_le_mul (pr f hf' I) (b _ (aux_sym_6713 f I) ((ex f hf').1 I)) (v.nonneg _) h_step_25883
      · have : f.q ^ m * M₀ ≤ (∑ f ∈ s₀, f.q + 1) ^ m * M₀ * ∏ l, M₁ l := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
          ((Finset.single_le_sum (f := fun f : aux_sym_2504 τ => f.q) (fun _ _ => Nat.zero_le _) hf).trans (Nat.le_succ _)) m)).trans
          (Nat.le_mul_of_pos_right _ P0)
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) h_step_25883)
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    · obtain ⟨f, hf, b⟩ := aux_sym_10648 aux_sym_2268
      have hf' : f ∈ S := Finset.mem_union_left _ hf
      rw [show val = _ from (ex f hf').2, Finset.mul_sum]
      refine sum_le_of_finset_lem_3 aux_sym_2268 _ _ h_step_25883 fun I _ => ?_
      rw [mul_left_comm, map_mul, map_mul]
      exact (mul_le_mul (pr f hf' I) ((mul_le_mul_of_nonneg_right (aux_le_lem_8456 aux_sym_2268 ((Dvd.intro_left _ rfl).mul_right _))
        (v.nonneg _)).trans (b _ (aux_sym_6713 f I) ((ex f hf').1 I))) (mul_nonneg (v.nonneg _) (v.nonneg _)) h_step_25883).trans_eq (mul_one _)
  · have h_step_35227 : ∀ i, x i ∈ B := fun i => hT (aux_sym_9222 i)
    rw [aeval_eq_of_mvpoly_lem_224 aux_sym_398 h_step_35227] at hl
    have aux_sym_7933 : aeval x (ψ l) ≠ 0 := fun e => by
      rw [e, show ev 0 = 0 from (aux_sym_398 0).trans (map_zero φ), map_zero] at hl
      exact zero_ne_one hl
    obtain ⟨f, hf, b⟩ := (c₁ ⟨l, aux_sym_7933⟩ B F φ ev v aux_sym_398 (fun y hy => hT (t2 _ y hy)) fun y hy => by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · have := congrArg v (aux_eq_lem_1141 aux_sym_398 (aeval_mem_of_mvpoly_lem_28 B B.algebraMap_mem h_step_35227 (ψ l)) (hT (aux_sym_8421 l)) aux_sym_7933)
        rw [map_mul, hl, mul_one, map_one] at this
        exact this.le
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
        exact hx i).2 aux_sym_2268
    have hf' : f ∈ S := Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hf⟩)
    have m1 : v (M₁ ⟨l, aux_sym_7933⟩) = 1 := le_antisymm (aux_le_lem_10200 aux_sym_2268 _)
      (v1.ge.trans (aux_le_lem_8456 aux_sym_2268 ((Finset.dvd_prod_of_mem _ (Finset.mem_univ _)).mul_left _)))
    simp only [m1, one_mul] at b
    rw [show val = _ from (ex f hf').2]
    refine sum_le_of_finset_lem_3 aux_sym_2268 _ _ zero_le_one fun I _ => ?_
    rw [map_mul]
    refine mul_le_one₀ ((prod_lem_108 v _ fun i => ?_).trans_eq (one_pow m)) (v.nonneg _)
      (b _ (Finset.mem_union_left _ (Finset.mem_union_left _ (aux_sym_6713 f I))) ((ex f hf').1 I))
    obtain ⟨aux_sym_7014, aux_sym_619, -⟩ := (aux_sym_1493 f hf').2 (I i)
    have aux_sym_8407 := b _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (I i))))) (hT aux_sym_7014)
    have aux_sym_6691 := b _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (I i)))) (hT aux_sym_619)
    have aux_sym_5404 := congrArg v (aux_eq_lem_1141 aux_sym_398 (hT aux_sym_7014) (hT aux_sym_619) (f.nz _))
    rw [map_mul, map_one] at aux_sym_5404
    have aux_sym_9087 : v (ev (f.z (I i))) = 1 := le_antisymm aux_sym_8407 (aux_sym_5404.ge.trans (mul_le_of_le_one_left (v.nonneg _) aux_sym_6691))
    obtain ⟨l', e⟩ := aux_sym_10578 f hf' (I i)
    rw [← e] at aux_sym_9087 ⊢
    exact hz i l' aux_sym_9087

end aux_sym_7646
