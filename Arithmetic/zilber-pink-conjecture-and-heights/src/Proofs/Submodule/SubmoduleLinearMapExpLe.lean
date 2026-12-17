import Proofs.Submodule.SubmoduleLinearMapTendstoNeZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G} {W : ℤ → Submodule ℝ G}

theorem AuxStruct67.aux_sym_5119 (C : AuxStruct67 κ θ) (x y : G) : κ x y ^ 2 ≤ aux_sym_6353 κ θ x x * aux_sym_6353 κ θ y y := by
  have := C.aux_sym_13 x (θ y)
  rwa [C.aux_eq_lem_4092, AuxStruct67.aux_sym_1750, C.sq, neg_sq] at this

theorem AuxStruct67.card_sum_le_of_finset_lem_15 (C : AuxStruct67 κ θ) {ι : Type} {s : Finset ι} {v : ι → G} {A : ℝ} (h : ∀ i ∈ s, aux_sym_6353 κ θ (v i) (v i) ≤ A) :
    aux_sym_6353 κ θ (∑ i ∈ s, v i) (∑ i ∈ s, v i) ≤ s.card ^ 2 * A := by
  rw [LinearMap.map_sum₂]
  refine (Finset.sum_le_card_nsmul _ _ (s.card * A) fun i hi => ?_).trans_eq (by rw [nsmul_eq_mul]; ring)
  rw [map_sum]
  refine (Finset.sum_le_card_nsmul _ _ A fun j hj => ?_).trans_eq (nsmul_eq_mul _ _)
  have := C.aux_sym_4426 (v i - v j)
  simp only [map_sub, LinearMap.sub_apply] at this
  linarith [h i hi, h j hj, C.aux_eq_lem_11920 (v i) (v j)]

theorem aux_eq_lem_14344 (c : ℝ) (x : G) : aux_sym_6353 κ θ (c • x) (c • x) = c ^ 2 * aux_sym_6353 κ θ x x := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem AuxStruct67.aux_lem_21772 (C : AuxStruct67 κ θ) (x y : G) : aux_sym_6353 κ θ (x + y) (x + y) ≤ 2 * aux_sym_6353 κ θ x x + 2 * aux_sym_6353 κ θ y y := by
  have := C.aux_sym_4426 (x - y)
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at this ⊢
  linarith

theorem AuxStruct67.aux_lem_975 (C : AuxStruct67 κ θ) (x y : G) : aux_sym_6353 κ θ (x - y) (x - y) ≤ 2 * aux_sym_6353 κ θ x x + 2 * aux_sym_6353 κ θ y y := by
  have := C.aux_sym_4426 (x + y)
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at this ⊢
  linarith

theorem AuxStruct67.aux_sym_115 (C : AuxStruct67 κ θ) {x : G} (h : ∀ u, κ u x = 0) : x = 0 :=
  C.aux_eq_zero_lem_1274 (by rw [AuxStruct67.aux_sym_1750, C.symm, h, neg_zero])

theorem AuxStruct67.aux_lem_4078 (C : AuxStruct67 κ θ) {x : G} (h : ∀ u : G, ⁅x, u⁆ = 0) : x = 0 := C.aux_sym_115 fun u => by
  rw [C.tr, show ad x = 0 from LinearMap.ext h, mul_zero, map_zero]

theorem aux_lem_361 (C : AuxStruct67 κ θ) (F : aux_sym_6424 W) (D : Dual κ W) {y E E' : G} (a : E ∈ W 1) (a' : E' ∈ W 1)
    (b : y - (E + θ E) ∈ W 0) (b' : y - (E' + θ E') ∈ W 0) : E = E' := by
  have m := sub_mem a a'
  refine sub_eq_zero.1 (C.aux_eq_zero_lem_1274 (neg_eq_zero.2 ((D 0 _).1 ?_ _ m)))
  rw [neg_zero]
  convert sub_mem (sub_mem b' b) (F.anti zero_le_one m) using 1
  rw [map_sub]
  abel

section
variable [FiniteDimensional ℝ G] (C : AuxStruct67 κ θ) (F : aux_sym_6424 W) (D : Dual κ W) {s : Finset ℤ}
  (hR : ∀ b, ∀ x ∈ aux_sym_8744 W θ b, x ≠ 0 → b ∈ s)
include C F D hR
theorem aux_eq_lem_7668 (x : G) : ∃ v : ℤ → G, ∑ c ∈ s, v c = x ∧ (∀ c, v c ∈ aux_sym_8744 W θ c) ∧
    (∀ c ∈ s, aux_sym_6353 κ θ (v c) x = aux_sym_6353 κ θ (v c) (v c)) ∧ ∀ f : ℤ → ℝ,
      aux_sym_6353 κ θ (∑ c ∈ s, f c • v c) (∑ c ∈ s, f c • v c) = ∑ c ∈ s, f c ^ 2 * aux_sym_6353 κ θ (v c) (v c) := by
  obtain ⟨π, -, h2, h3, -⟩ := aux_decl_481 C F D hR
  have k : ∀ (f : ℤ → ℝ), ∀ c ∈ s, aux_sym_6353 κ θ (π c x) (∑ d ∈ s, f d • π d x) = f c * aux_sym_6353 κ θ (π c x) (π c x) := fun f c m => by
    rw [map_sum, Finset.sum_eq_single_of_mem c m fun d _ n => by
      rw [map_smul, aux_eq_zero_lem_138 C F D (h3 c x).1 (h3 d x).1 n, smul_zero], map_smul, smul_eq_mul]
  refine ⟨(π · x), h2 x, fun c => (h3 c x).1, fun c m => by
    simpa only [Pi.one_apply, one_smul, h2, one_mul] using k 1 c m, fun f => ?_⟩
  rw [LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun c m => ?_
  rw [LinearMap.map_smul₂, k f c m, smul_eq_mul]
  ring

theorem aux_sym_2719 {g : G →ₗ[ℝ] G} {f : ℤ → ℝ} (hg : ∀ b, ∀ x ∈ aux_sym_8744 W θ b, g x = f b • x) {b : ℤ} {x : G} (hx : x ∈ W b) {A : ℝ}
    (hA : ∀ c ∈ s, b ≤ c → f c ^ 2 ≤ A) : aux_sym_6353 κ θ (g x) (g x) ≤ A * aux_sym_6353 κ θ x x := by
  obtain ⟨v, e, m, o, q⟩ := aux_eq_lem_7668 C F D hR x
  have e1 : g x = ∑ c ∈ s, f c • v c := by
    rw [← e, map_sum]
    exact Finset.sum_congr rfl fun c _ => hg c _ (m c)
  have e2 := q 1
  simp only [Pi.one_apply, one_smul, e, one_pow, one_mul] at e2
  rw [e1, q, e2, Finset.mul_sum]
  refine Finset.sum_le_sum fun c k => ?_
  rcases le_or_gt b c with l | l
  · exact mul_le_mul_of_nonneg_right (hA c k l) (C.aux_sym_4426 _)
  · rw [← o c k, C.aux_eq_lem_11920, aux_eq_zero_lem_374 F D (m c) l hx, mul_zero, mul_zero]
end

variable {ι : Type} {bs : Basis ι ℝ G} {a : Option ι → ℤ} {ψ : ℤ → ℝ} {h x : G} {g : ℝ}
theorem aux_lem_32651 (i : ι) : bs i ∉ aux_sym_1473 bs a (a (some i) + 1) := fun m => by
  have := aux_iff_lem_1007.1 m i (by simp)
  omega

variable (κ θ bs a ψ h g) in
structure aux_sym_1601 : Prop where
  C : AuxStruct67 κ θ
  F : aux_sym_6424 (aux_sym_1473 bs a)
  D : Dual κ (aux_sym_1473 bs a)
  p : θ h = -h
  aux_sym_9805 : ∀ i, ⁅h, bs i⁆ - ψ (a (some i)) • bs i ∈ aux_sym_1473 bs a (a (some i) + 1)
  z : a none = 0 ∧ ψ 0 = 0 ∧ 0 ≤ g
  aux_sym_10411 : ∀ i j, a j < a i → g ≤ ψ (a i) - ψ (a j)

variable [Fintype ι]
theorem aux_decl_429 (C : AuxStruct67 κ θ) (F : aux_sym_6424 (aux_sym_1473 bs a)) (D : Dual κ (aux_sym_1473 bs a)) (b : ℤ) :
    ∀ x ∈ aux_sym_8744 (aux_sym_1473 bs a) θ b, x ≠ 0 → b ∈ Finset.univ.image a := fun x m n => by
  simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using ne_zero_of_linear_map_lem_3 C F D b x m n

namespace aux_sym_1601
variable (S : aux_sym_1601 κ θ bs a ψ h g)
include S
omit [Fintype ι] in
theorem mono {i j : Option ι} (l : a j ≤ a i) : ψ (a j) ≤ ψ (a i) :=
  l.eq_or_lt.elim (fun e => e ▸ le_rfl) fun k => by linarith [S.aux_sym_10411 i j k, S.z.2.2]

theorem aux_sym_251 (b : ℤ) : ∀ x ∈ aux_sym_1473 bs a b, ⁅h, x⁆ - ψ b • x ∈ aux_sym_1473 bs a (b + 1) := fun _ m =>
  mem_comap.1 <| le_of_submodule_lem_3 (P := (aux_sym_1473 bs a (b + 1)).comap (ad h - ψ b • LinearMap.id)) (fun i l => by
    show ⁅h, bs i⁆ - ψ b • bs i ∈ aux_sym_1473 bs a (b + 1)
    rcases l.eq_or_lt with rfl | k
    · exact S.aux_sym_9805 i
    · convert add_mem (aux_lem_4307 (show b + 1 ≤ _ by omega) (S.aux_sym_9805 i))
        (smul_mem _ (ψ (a (some i)) - ψ b) (aux_lem_4307 (show b + 1 ≤ _ by omega) (aux_mem_lem_2727 i))) using 1
      module) m

theorem aux_sym_5353 (b : ℤ) : AuxNs3073 h (aux_sym_1473 bs a b) := fun x m => by
  simpa using add_mem (aux_lem_4307 (le_add_of_nonneg_right zero_le_one) (S.aux_sym_251 b x m)) (smul_mem _ (ψ b) m)

theorem ac (b : ℤ) : ∀ x ∈ aux_sym_8744 (aux_sym_1473 bs a) θ b, ⁅h, x⁆ = ψ b • x := fun x m => by
  have k := S.aux_sym_251 b x m.1
  refine sub_eq_zero.1 (S.C.aux_eq_zero_lem_1274 ?_)
  have e1 := aux_eq_zero_lem_374 S.F S.D m (lt_add_one b) k
  have e2 := aux_eq_zero_lem_374 S.F S.D m (lt_add_one b) (S.aux_sym_5353 _ _ k)
  rw [S.C.aux_lem_9626, S.p, neg_lie, map_neg, neg_neg] at e2
  generalize hz : ⁅h, x⁆ - ψ b • x = z at e1 e2 ⊢
  nth_rw 2 [← hz]
  rw [map_sub, map_smul, e1, e2, smul_zero, sub_zero]

theorem aux_sym_7358 {l : ℝ} (e : ⁅h, x⁆ = l • x) (n : x ≠ 0) : ∃ i, l = ψ (a i) ∧ x ∈ aux_sym_1473 bs a (a i) := by
  obtain ⟨i, m, k⟩ := (bs.repr x).support.exists_min_image (fun i => a (some i)) (by simpa using n)
  have w : x ∈ aux_sym_1473 bs a (a (some i)) := aux_iff_lem_1007.2 fun j u => k j (Finsupp.mem_support_iff.2 u)
  refine ⟨some i, by_contra fun u => ?_, w⟩
  have := S.aux_sym_251 _ x w
  rw [e, ← sub_smul, smul_mem_iff _ (sub_ne_zero.2 u)] at this
  have := aux_iff_lem_1007.1 this i (Finsupp.mem_support_iff.1 m)
  omega

theorem aux_sym_233 {l : ℝ} (e : ⁅h, x⁆ = l • x) (aux_sym_7933 : 0 < l) : x ∈ aux_sym_1473 bs a 1 ∧ (x ≠ 0 → g ≤ l) := by
  by_cases n : x = 0
  · exact ⟨n ▸ zero_mem _, fun k => absurd n k⟩
  obtain ⟨i, rfl, m⟩ := S.aux_sym_7358 e n
  have k : a none < a i := lt_of_not_ge fun k => by
    have := S.mono k
    rw [S.z.1, S.z.2.1] at this
    linarith
  have := S.aux_sym_10411 _ _ k
  rw [S.z.1] at this k
  exact ⟨aux_lem_4307 k m, fun _ => by rwa [S.z.2.1, sub_zero] at this⟩

theorem aux_sym_1389 (aux_sym_6713 : 0 < g) (e : ⁅h, x⁆ = 0) : x ∈ aux_sym_1473 bs a 0 := by
  by_cases n : x = 0
  · exact n ▸ zero_mem _
  obtain ⟨i, k, m⟩ := S.aux_sym_7358 (l := 0) (by rw [e, zero_smul]) n
  refine aux_lem_4307 (le_of_not_gt fun u => ?_) m
  have := S.aux_sym_10411 none i (S.z.1 ▸ u)
  rw [S.z.1, S.z.2.1, ← k] at this
  linarith

variable [FiniteDimensional ℝ G]
theorem aux_decl_120 (i : Option ι) : ∃ j, a j = -a i ∧ ψ (a j) = -ψ (a i) := by
  rcases i with _ | i
  · exact ⟨none, by simp [S.z.1, S.z.2.1]⟩
  obtain ⟨v, m, k⟩ := aux_mem_lem_2784 S.C S.F S.D _ _ (aux_mem_lem_2727 i)
  have n : θ v ≠ 0 := fun z => aux_lem_32651 i (by rwa [← S.C.sq v, z, map_zero, sub_zero] at k)
  obtain ⟨j, e⟩ := ne_zero_of_linear_map_lem_3 S.C S.F S.D _ _ (aux_mem_lem_1747 S.C m) n
  exact ⟨j, e, e ▸ aux_eq_lem_3946 n (S.ac _ _ (aux_mem_lem_1747 S.C m)) (S.C.aux_eq_lem_9289 S.p (S.ac _ _ m))⟩

theorem aux_sym_35 {t : G →ₗ[ℝ] G} (aux_sym_6786 : Function.Surjective t) (t1 : ∀ x y, t ⁅x, y⁆ = ⁅t x, t y⁆) (t2 : ∀ x, t (θ x) = θ (t x))
    (aux_sym_9222 : ∀ i j, 0 < a (some i) + a (some j) → κ (bs j) (t (bs i)) = 0) : t h = h := by
  have k : ∀ b, aux_sym_1473 bs a b ≤ (aux_sym_1473 bs a b).comap t := fun b => le_of_submodule_lem_3 fun i l => by
    have := (S.D (-b) (t (bs i))).2 fun u m =>
      le_of_submodule_lem_3 (P := LinearMap.ker (κ.flip (t (bs i)))) (fun j r => aux_sym_9222 i j (by omega)) m
    rwa [neg_neg] at this
  refine sub_eq_zero.1 (S.C.aux_lem_4078 (aux_sym_6786.forall.2 (eq_of_submodule_linear_map_lem (aux_sym_6579 S.C S.F S.D) (A := ad (t h - h) ∘ₗ t) (B := 0) fun b x m => ?_)))
  show ⁅t h - h, t x⁆ = 0
  rw [sub_lie, ← t1, S.ac b x m, S.ac b (t x) ⟨k _ m.1, mem_comap.2 (t2 x ▸ k _ m.2)⟩, map_smul, sub_self]
end aux_sym_1601

theorem sum_eq_lem_442 (C : AuxStruct67 κ θ) {d : ι → G} {Δ : ℝ} (aux_sym_4684 : ∀ x i, κ x (d i) = Δ * bs.repr x i) (x : G) :
    Δ • x = ∑ i, κ (bs i) x • d i := sub_eq_zero.1 (C.aux_sym_115 fun u => by
  rw [map_sub, map_sum, map_smul, sub_eq_zero]
  conv_lhs => rw [← bs.sum_repr u, LinearMap.map_sum₂, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, aux_sym_4684, LinearMap.smul_apply]
  simp only [smul_eq_mul]
  ring)

variable [FiniteDimensional ℝ G] {χ : Option ι → ℝ} {u Δ : ℝ} {d : ι → G} (C : AuxStruct67 κ θ) (u1 : 1 ≤ u) (pos : ∀ i, 0 < χ i)
  (up : ∀ i j, |aux_sym_6353 κ θ (bs i) (bs j)| ≤ u * χ (some i)) (lo : ∀ x i, χ (some i) * bs.repr x i ^ 2 ≤ u * aux_sym_6353 κ θ x x)
include C u1 pos up lo
theorem aux_lem_24594 (h0 : χ none = 1) (a0 : a none = 0) (val : ∀ i j k l, χ k * χ l ≤ u ^ 4 * (χ i * χ j) → a i + a j ≤ a k + a l)
    (aux_sym_7014 : ∀ i j k, ∃ m : ℤ, bs.repr ⁅bs i, bs j⁆ k = m) (aux_sym_619 : ∀ i j, ∃ m : ℤ, κ (bs i) (bs j) = m)
    (aux_sym_2634 : ∀ i k, ∃ m : ℤ, bs.repr (d i) k = m) (aux_sym_4684 : ∀ x i, κ x (d i) = Δ * bs.repr x i) (d0 : Δ ≠ 0) (d1 : Δ ^ 2 ≤ u ^ 2) :
    aux_sym_6424 (aux_sym_1473 bs a) ∧ Dual κ (aux_sym_1473 bs a) := by
  have u0 : 0 < u := by linarith
  have z : ∀ {r : ℝ}, (∃ m : ℤ, r = m) → r ≠ 0 → 1 ≤ r ^ 2 := by
    rintro _ ⟨m, rfl⟩ n
    exact_mod_cast sq_pos_of_ne_zero (Int.cast_ne_zero.1 n)
  have sz : ∀ x k, (∃ m : ℤ, bs.repr x k = m) → bs.repr x k ≠ 0 → χ (some k) ≤ u * aux_sym_6353 κ θ x x := fun x k m n =>
    (le_mul_of_one_le_right (pos _).le (z m n)).trans (lo x k)
  have two : ∀ i j, aux_sym_6353 κ θ (bs i) (bs i) * aux_sym_6353 κ θ (bs j) (bs j) ≤ u ^ 2 * (χ (some i) * χ (some j)) := fun i j =>
    (mul_le_mul (le_of_abs_le (up i i)) (le_of_abs_le (up j j)) (C.aux_sym_4426 _) (mul_pos u0 (pos _)).le).trans_eq (by ring)
  have aux_sym_9569 : ∀ {k : ℕ} i j, k ≤ 4 → u ^ k * (χ i * χ j) ≤ u ^ 4 * (χ i * χ j) := fun i j l =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ u1 l) (mul_pos (pos _) (pos _)).le
  obtain ⟨B, hB⟩ := (Set.finite_range fun i => |a i|).bddAbove
  replace hB := fun i => abs_le.1 (hB ⟨some i, rfl⟩)
  refine ⟨⟨aux_lem_4307, ⟨B + 1, le_bot_iff.1 (le_of_submodule_lem_3 fun i h => by have := hB i; omega),
    top_le_iff.1 fun x _ => aux_iff_lem_1007.2 fun i _ => by have := hB i; omega⟩, fun b b' x hx z hz => ?_⟩,
    fun b x => ⟨fun hx u hu => ?_, fun h => ?_⟩⟩
  · refine le_of_submodule_lem_3 (P := (aux_sym_1473 bs a (b + b')).comap (ad x)) (fun j hj => ?_) hz
    show ⁅x, bs j⁆ ∈ aux_sym_1473 bs a (b + b')
    rw [← lie_skew, neg_mem_iff]
    refine le_of_submodule_lem_3 (P := (aux_sym_1473 bs a (b + b')).comap (ad (bs j))) (fun i hi => aux_iff_lem_1007.2 fun k n => ?_) hx
    have := val (some j) (some i) (some k) none (by
      rw [h0, mul_one]
      exact ((sz _ k (aux_sym_7014 j i k) n).trans ((mul_le_mul_of_nonneg_left ((C.aux_decl_381 _ _).trans (two j i)) u0.le).trans_eq
        (by ring))).trans (aux_sym_9569 (k := 3) _ _ (by norm_num)))
    omega
  · refine le_of_submodule_lem_3 (P := LinearMap.ker (κ u)) (fun j hj => ?_) hx
    refine le_of_submodule_lem_3 (P := LinearMap.ker (κ.flip (bs j))) (fun i hi => by_contra fun n : κ (bs i) (bs j) ≠ 0 => ?_) hu
    have := val (some i) (some j) none none (by
      rw [h0, mul_one]
      exact (z (aux_sym_619 i j) n).trans ((C.aux_sym_5119 _ _).trans ((two i j).trans (aux_sym_9569 _ _ (by norm_num)))))
    omega
  · rw [← smul_mem_iff _ d0, sum_eq_lem_442 C aux_sym_4684]
    refine sum_mem fun i _ => ?_
    by_cases l : b + 1 ≤ a (some i)
    · rw [h _ (aux_lem_4307 l (aux_mem_lem_2727 i)), zero_smul]
      exact zero_mem _
    refine smul_mem _ _ (aux_iff_lem_1007.2 fun k n => ?_)
    have aux_sym_5336 := sz _ k (aux_sym_2634 i k) n
    have aux_sym_5555 := lo (θ (d i)) i
    have aux_sym_3657 : aux_sym_6353 κ θ (d i) (d i) = -(Δ * bs.repr (θ (d i)) i) := by rw [AuxStruct67.aux_sym_1750, C.symm, aux_sym_4684]
    have q0 : 0 < aux_sym_6353 κ θ (d i) (d i) := (mul_pos_iff_of_pos_left u0).1 ((pos _).trans_le aux_sym_5336)
    rw [C.aux_eq_lem_4092] at aux_sym_5555
    have aux_sym_9236 : χ (some i) * aux_sym_6353 κ θ (d i) (d i) ≤ u ^ 3 := le_of_mul_le_mul_right (by
      calc _ = Δ ^ 2 * (χ (some i) * bs.repr (θ (d i)) i ^ 2) := by rw [aux_sym_3657]; ring
        _ ≤ u ^ 2 * (u * aux_sym_6353 κ θ (d i) (d i)) := mul_le_mul d1 aux_sym_5555 (mul_nonneg (pos _).le (sq_nonneg _)) (sq_nonneg _)
        _ = _ := by ring) q0
    have := val none none (some k) (some i) (by
      rw [h0, mul_one, mul_one]
      calc _ ≤ u * aux_sym_6353 κ θ (d i) (d i) * χ (some i) := mul_le_mul_of_nonneg_right aux_sym_5336 (pos _).le
        _ = u * (χ (some i) * aux_sym_6353 κ θ (d i) (d i)) := by ring
        _ ≤ u * u ^ 3 := mul_le_mul_of_nonneg_left aux_sym_9236 u0.le
        _ = _ := by ring)
    omega

theorem aux_lem_30277 (S : aux_sym_1601 κ θ bs a ψ h g) {B : ℝ} (aux_sym_9577 : 0 ≤ B) (hB : ∀ i, Real.exp (ψ (a i)) ^ 2 * χ i ≤ B)
    (cd : (Fintype.card ι : ℝ) + 1 ≤ u) {e : G →ₗ[ℝ] G} (he : ∀ (c : ℝ) v, ⁅h, v⁆ = c • v → e v = Real.exp c • v) (i : ι) :
    aux_sym_6353 κ θ (e (bs i)) (e (bs i)) ≤ u ^ 6 * B := by
  have u0 : 0 < u := by linarith
  obtain ⟨v, e0, m, o, q⟩ := aux_eq_lem_7668 C S.F S.D (aux_decl_429 C S.F S.D) (bs i)
  have e1 : e (bs i) = ∑ c ∈ Finset.univ.image a, Real.exp (ψ c) • v c := by
    rw [← e0, map_sum]
    exact Finset.sum_congr rfl fun c _ => he _ _ (S.ac c _ (m c))
  rw [e1, q]
  refine (Finset.sum_le_card_nsmul _ _ (u ^ 5 * B) fun c hc => ?_).trans ?_
  · have k := o c hc
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
    replace m := (m (a j)).1
    generalize v (a j) = w at k m
    rcases (C.aux_sym_4426 w).eq_or_lt with z | z
    · rw [← z, mul_zero]
      positivity
    refine le_of_mul_le_mul_right ?_ z
    have aux_sym_5336 : Real.exp (ψ (a j)) * aux_sym_6353 κ θ w w = ∑ l, Real.exp (ψ (a j)) * (bs.repr w l * aux_sym_6353 κ θ (bs l) (bs i)) := by
      rw [← k, ← Finset.mul_sum]
      conv_lhs => rw [← bs.sum_repr w, LinearMap.map_sum₂]
      simp only [LinearMap.map_smul₂, smul_eq_mul]
    have aux_sym_5555 : ∀ l ∈ Finset.univ, (Real.exp (ψ (a j)) * (bs.repr w l * aux_sym_6353 κ θ (bs l) (bs i))) ^ 2 ≤ u ^ 3 * B * aux_sym_6353 κ θ w w :=
      fun l _ => by
        by_cases n : bs.repr w l = 0
        · rw [n, zero_mul, mul_zero, zero_pow two_ne_zero]
          positivity
        have p := (pos (some l)).le
        have r1 := sq_le_sq' (abs_le.1 (up l i)).1 (abs_le.1 (up l i)).2
        have r2 := Real.exp_le_exp.2 (S.mono (i := some l) (aux_iff_lem_1007.1 m l n))
        calc _ = Real.exp (ψ (a j)) ^ 2 * bs.repr w l ^ 2 * aux_sym_6353 κ θ (bs l) (bs i) ^ 2 := by ring
          _ ≤ Real.exp (ψ (a (some l))) ^ 2 * bs.repr w l ^ 2 * (u * χ (some l)) ^ 2 := by gcongr
          _ = u ^ 2 * (Real.exp (ψ (a (some l))) ^ 2 * χ (some l)) * (χ (some l) * bs.repr w     l ^ 2) := by ring
          _ ≤ u ^ 2 * B * (u * aux_sym_6353 κ θ w w) := 
            mul_le_mul (mul_le_mul_of_nonneg_left (hB _) (sq_nonneg _)) (lo _ _) (by positivity) (by positivity)
          _ = _ := by ring
    have aux_sym_3657 := Finset.sum_le_card_nsmul _ _ _ aux_sym_5555
    have h_step_32550 : (Fintype.card ι : ℝ) ≤ u := by linarith
    rw [nsmul_eq_mul, Finset.card_univ] at aux_sym_3657
    calc _ = (Real.exp (ψ (a j)) * aux_sym_6353 κ θ w w) ^ 2 := by ring
      _ ≤ Fintype.card ι * (Fintype.card ι * (u ^ 3 * B *      aux_sym_6353 κ θ w w)) := by
        rw [aux_sym_5336]
        exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left aux_sym_3657 (Nat.cast_nonneg _))
      _ ≤ u * (u * (u ^ 3 * B * aux_sym_6353 κ θ w w)) := by gcongr
      _ = _ := by ring
  · have : ((Finset.univ.image a).card : ℝ) ≤ u := le_trans (by
      exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_univ.trans Fintype.card_option)) cd
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by ring)

end aux_sym_6671.N.A
