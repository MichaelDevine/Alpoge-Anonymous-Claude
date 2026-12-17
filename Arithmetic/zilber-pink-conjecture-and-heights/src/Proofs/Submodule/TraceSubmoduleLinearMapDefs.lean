import Proofs.Submodule.SubmoduleLinearMapFinsetIff

set_option autoImplicit false

noncomputable section
namespace aux_sym_6671.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]

structure AuxStruct67 (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) : Prop where
  tr : ∀ x y, κ x y = LinearMap.trace ℝ G (ad x * ad y)
  sq : ∀ x, θ (θ x) = x
  lie : ∀ x y, θ ⁅x, y⁆ = ⁅θ x, θ y⁆
  iso : ∀ x y, κ (θ x) y = κ x (θ y)
  pos : ∀ x, x ≠ 0 → κ x (θ x) < 0
def aux_sym_6353 (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) : G →ₗ[ℝ] G →ₗ[ℝ] ℝ := -κ.compl₂ θ

namespace AuxStruct67
variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G}
theorem aux_sym_1750 (x y : G) : aux_sym_6353 κ θ x y = -κ x (θ y) := rfl
variable (C : AuxStruct67 κ θ)
include C
theorem symm (x y : G) : κ x y = κ y x := by rw [C.tr, C.tr, LinearMap.trace_mul_comm]
theorem aux_decl_130 (a x y : G) : κ ⁅a, x⁆ y = -κ x ⁅a, y⁆ := by
  rw [C.tr, C.tr]
  exact LieModule.traceForm_apply_lie_apply' ℝ G G a x y
theorem aux_eq_lem_11920 (x y : G) : aux_sym_6353 κ θ x y = aux_sym_6353 κ θ y x := by rw [aux_sym_1750, aux_sym_1750, C.symm, C.iso]
theorem aux_eq_lem_4092 (x y : G) : aux_sym_6353 κ θ (θ x) (θ y) = aux_sym_6353 κ θ x y := by rw [aux_sym_1750, aux_sym_1750, C.iso, C.sq]
theorem aux_lem_9626 (a x y : G) : aux_sym_6353 κ θ ⁅a, x⁆ y = -aux_sym_6353 κ θ x ⁅θ a, y⁆ := by rw [aux_sym_1750, aux_sym_1750, C.aux_decl_130, C.lie, C.sq]
theorem aux_lt_lem_13 {x : G} (h : x ≠ 0) : 0 < aux_sym_6353 κ θ x x := neg_pos.2 (C.pos x h)
theorem aux_sym_4426 (x : G) : 0 ≤ aux_sym_6353 κ θ x x := (eq_or_ne x 0).elim (fun e => by simp [e]) fun h => (C.aux_lt_lem_13 h).le
theorem aux_eq_zero_lem_1274 {x : G} (h : aux_sym_6353 κ θ x x = 0) : x = 0 := by_contra fun n => (C.aux_lt_lem_13 n).ne' h
theorem aux_sym_13 (x y : G) : aux_sym_6353 κ θ x y ^ 2 ≤ aux_sym_6353 κ θ x x * aux_sym_6353 κ θ y y := by
  have := discrim_le_zero (a := aux_sym_6353 κ θ x x) (b := 2 * aux_sym_6353 κ θ x y) (c := aux_sym_6353 κ θ y y) fun t => by
    have := C.aux_sym_4426 (t • x + y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, C.aux_eq_lem_11920 y x] at this
    linarith
  rw [discrim] at this
  linarith
theorem aux_eq_lem_9289 {h x : G} {c : ℝ} (p : θ h = -h) (e : ⁅h, x⁆ = c • x) : ⁅h, θ x⁆ = -c • θ x := by
  have := congrArg θ e
  rw [C.lie, p, neg_lie, map_smul] at this
  rw [neg_smul, ← this, neg_neg]
theorem aux_sym_8686 {h x y : G} {a b : ℝ} (p : θ h = -h) (hx : ⁅h, x⁆ = a • x) (hy : ⁅h, y⁆ = b • y) (n : a ≠ b) :
    aux_sym_6353 κ θ x y = 0 := by
  have := C.aux_lem_9626 h x y
  simp only [p, hx, hy, neg_lie, map_neg, map_smul, LinearMap.smul_apply, smul_eq_mul, neg_neg] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left n
theorem aux_le_lem_128 {e u : G} (h : ⁅e, u⁆ = 0) : 0 ≤ aux_sym_6353 κ θ ⁅(-4 : ℝ) • ⁅e, θ e⁆, u⁆ u := by
  rw [smul_lie, lie_lie, h, lie_zero, sub_zero, map_smul, LinearMap.smul_apply, C.aux_lem_9626, smul_eq_mul]
  linarith [C.aux_sym_4426 ⁅θ e, u⁆]

@[reducible] def aux_sym_216 : InnerProductSpace.Core ℝ G where
  inner x y := aux_sym_6353 κ θ x y
  conj_inner_symm x y := C.aux_eq_lem_11920 y x
  re_inner_nonneg := C.aux_sym_4426
  add_left x y z := by simp
  smul_left x y r := by simp
  definite _ := C.aux_eq_zero_lem_1274

variable [FiniteDimensional ℝ G]
theorem aux_sym_5505 {h : G} (p : θ h = -h) : auxDef_12314 h := by
  letI := C.aux_sym_216.toNormedAddCommGroup
  letI : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.aux_sym_216.toCore
  exact orthogonal_eq_bot_iff.1 (LinearMap.IsSymmetric.orthogonalComplement_iSup_eigenspaces_eq_bot (T := ad h)
    fun x y => (C.aux_lem_9626 h x y).trans (by rw [p, neg_lie, map_neg, neg_neg]; rfl))

theorem proj (S : Submodule ℝ G) (x : G) : ∃ r ∈ S, ∀ u ∈ S, aux_sym_6353 κ θ u (x - r) = 0 := by
  letI := C.aux_sym_216.toNormedAddCommGroup
  letI : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.aux_sym_216.toCore
  obtain ⟨r, a, z, b, rfl⟩ := S.exists_add_mem_mem_orthogonal x
  exact ⟨r, a, fun u h => by rw [add_sub_cancel_left]; exact b u h⟩

theorem aux_decl_381 (x y : G) : aux_sym_6353 κ θ ⁅x, y⁆ ⁅x, y⁆ ≤ aux_sym_6353 κ θ x x * aux_sym_6353 κ θ y y := by
  letI := C.aux_sym_216.toNormedAddCommGroup
  letI : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.aux_sym_216.toCore
  let b := stdOrthonormalBasis ℝ G
  have e : aux_sym_6353 κ θ x x = ∑ i, inner ℝ ⁅θ x, b i⁆ ⁅θ x, b i⁆ := by
    rw [aux_sym_1750, C.tr, LinearMap.trace_eq_sum_inner _ b, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => neg_eq_iff_eq_neg.2 ((C.aux_eq_lem_11920 _ _).trans (C.aux_lem_9626 _ _ _))
  rw [e, Finset.sum_mul]
  refine (b.sum_inner_mul_inner ⁅x, y⁆ ⁅x, y⁆).ge.trans (Finset.sum_le_sum fun i _ => ?_)
  have := C.aux_sym_13 y ⁅θ x, b i⁆
  show aux_sym_6353 κ θ _ _ * aux_sym_6353 κ θ _ _ ≤ aux_sym_6353 κ θ _ _ * _
  rw [C.aux_eq_lem_11920 (b i), C.aux_lem_9626]
  linarith
end AuxStruct67

theorem aux_lem_7927 [FiniteDimensional ℝ G] {h : G} {S P : Submodule ℝ G} (d : auxDef_12314 h) (s : AuxNs3073 h S)
    (H : ∀ (c : ℝ), ∀ x ∈ S, x ≠ 0 → ⁅h, x⁆ = c • x → x ∈ P) : S ≤ P := aux_sym_5845 d s fun c x a b => by
  by_cases n : x = 0
  exacts [n ▸ P.zero_mem, H c x a n b]

theorem aux_sym_162 {w a b c : G} (ha : ⁅w, a⁆ = (2 : ℝ) • a) (hb : ⁅w, b⁆ = (-2 : ℝ) • b) (hc : ⁅w, c⁆ = 0)
    (h : a + b + c = 0) : a = 0 ∧ c = 0 := by
  have h1 := congrArg (⁅w, ·⁆) h
  have h2 := congrArg (⁅w, ·⁆) h1
  simp only [lie_add, ha, hb, hc, lie_zero, lie_smul] at h1 h2
  exact ⟨by linear_combination (norm := module) (1 / 4 : ℝ) • h1 + (1 / 8 : ℝ) • h2,
    by linear_combination (norm := module) h - (1 / 4 : ℝ) • h2⟩

structure Or (θ : G →ₗ[ℝ] G) (y : G) {r : ℕ} (e : Fin r → G) : Prop where
  aux_sym_2758 : ∀ i j, ⁅e i, e j⁆ = 0
  aux_sym_2110 : ∀ i j, i ≠ j → ⁅e i, θ (e j)⁆ = 0
  aux_sym_5108 : ∀ i, ⁅y - ∑ j, (e j + θ (e j)), e i⁆ = 0
  he : ∀ i, ⁅aux_sym_260 e (θ ∘ e) i, e i⁆ = (2 : ℝ) • e i
structure AuxNs5672 (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) (y : G) (p : ∀ r, (Fin r → G) → Prop) : Prop extends AuxStruct67 κ θ where
  fix : θ y = y
  aux_sym_5619 : ∀ v, θ v = v → ⁅y, v⁆ = 0
  spec : ∀ H, θ H = -H → ∃ (r : ℕ) (e : Fin r → G) (l : Fin r → ℝ), StrictAnti l ∧ (∀ i, 0 < l i ∧ e i ≠ 0) ∧ p r e ∧
    Or θ y e ∧ H = aux_sym_2504.aux_decl_381 e (θ ∘ e) l
structure AuxNs2322 (θ : G →ₗ[ℝ] G) (y E w : G) : Prop where
  eq : w = (-4 : ℝ) • ⁅E, θ E⁆
  top : ⁅w, E⁆ = (2 : ℝ) • E
  mid : ⁅w, y - (E + θ E)⁆ = 0
  aux_sym_7269 : ∀ (c : ℝ) (x : G), 2 < |c| → ⁅w, x⁆ = c • x → x = 0

section
variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G} {y E w N : G} {p : ∀ r, (Fin r → G) → Prop} {r : ℕ} {e : Fin r → G}

theorem Or.aux_lem_193 (O : Or θ y e) (i j : Fin r) : ⁅aux_sym_260 e (θ ∘ e) i, e j⁆ = (if i = j then (2 : ℝ) else 0) • e j := by
  split_ifs with n
  · exact n ▸ O.he i
  · rw [zero_smul]
    exact aux_eq_zero_lem_907 (O.aux_sym_2758 i j) (by rw [← lie_skew, Function.comp_apply, O.aux_sym_2110 j i (Ne.symm n), neg_zero])
theorem Or.aux_sym_7598 (O : Or θ y e) (l : Fin r → ℝ) (j : Fin r) : ⁅aux_sym_2504.aux_decl_381 e (θ ∘ e) l, e j⁆ = (2 * l j) • e j := by
  simpa [mul_comm] using aux_sym_2504.sum_eq_lem_572 (fun i => O.aux_lem_193 i j) l
theorem Or.aux_sym_243 (O : Or θ y e) (s : Finset (Fin r)) (a b : Fin r → ℝ) :
    (-4 : ℝ) • ⁅∑ i ∈ s, a i • e i, θ (∑ i ∈ s, b i • e i)⁆ = ∑ i ∈ s, (a i * b i) • aux_sym_260 e (θ ∘ e) i := by
  rw [sum_lie, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_sum, lie_sum, Finset.sum_eq_single_of_mem i hi fun j _ n => by simp [O.aux_sym_2110 i j n.symm]]
  simp only [map_smul, smul_lie, lie_smul, aux_sym_260, Function.comp_apply]
  module
theorem Or.aux_sym_284 (P : AuxNs5672 κ θ y p) (O : Or θ y e) (i : Fin r) : ⁅aux_sym_260 e (θ ∘ e) i, y - ∑ j, (e j + θ (e j))⁆ = 0 := by
  have := congrArg θ (O.aux_sym_5108 i)
  simp only [P.lie, map_sub, map_sum, map_add, P.fix, P.sq, map_zero, add_comm (θ _)] at this
  exact aux_eq_zero_lem_907 (by rw [← lie_skew, O.aux_sym_5108, neg_zero]) (by rw [← lie_skew, Function.comp_apply, this, neg_zero])

def aux_sym_2217 (y N : G) : G := (2 : ℝ) • ⁅N, y⁆
def AuxNs195 (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) (y w : G) (c : ℝ) : Set G :=
  {N | N ∈ ev w 2 ∧ ∀ u ∈ ev w 2, c * aux_sym_6353 κ θ u u ≤ aux_sym_6353 κ θ ⁅aux_sym_2217 y N, u⁆ u}
def aux_sym_733 (U : Submodule ℝ G) : Set G := {N | ∀ u ∈ U, ∃ v, u = ⁅N, ⁅N, v⁆⁆}

theorem AuxNs2322.aux_sym_1303 (T : AuxNs2322 θ y E w) {u v : G} (a : u ∈ ev w 2) (b : v ∈ ev w 2) : ⁅u, v⁆ = 0 :=
  T.aux_sym_7269 _ _ (by norm_num) (aux_eq_lem_4061 (aux_lem_16614.1 a) (aux_lem_16614.1 b))

variable (P : AuxNs5672 κ θ y p) (T : AuxNs2322 θ y E w)
include P T
theorem AuxNs2322.aux_sym_191 : θ w = -w := by rw [T.eq, map_smul, P.lie, P.sq, ← lie_skew, smul_neg]

theorem AuxNs2322.aux_sym_7933 (h : N ∈ ev w 2) : ⁅N, y - (E + θ E)⁆ = 0 ∧ ⁅N, y⁆ = ⁅N, θ E⁆ := by
  have n := T.aux_sym_191 P
  have a := P.aux_sym_5619 (N + θ N) (by rw [map_add, P.sq, add_comm])
  have b := T.aux_sym_1303 (aux_lem_16614.2 T.top) h
  have b' := congrArg θ b
  rw [P.lie, map_zero] at b'
  have m := T.mid.trans (zero_smul ℝ (y - (E + θ E))).symm
  have k := (aux_sym_162 (w := w) (a := ⁅y - (E + θ E), N⁆) (b := ⁅y - (E + θ E), θ N⁆) (c := ⁅E, θ N⁆ + ⁅θ E, N⁆)
    (by simpa only [zero_add] using aux_eq_lem_4061 m (aux_lem_16614.1 h))
    (by simpa only [zero_add] using aux_eq_lem_4061 m (P.aux_eq_lem_9289 n (aux_lem_16614.1 h)))
    (by rw [lie_add, aux_eq_lem_4061 T.top (P.aux_eq_lem_9289 n (aux_lem_16614.1 h)), aux_eq_lem_4061 (P.aux_eq_lem_9289 n T.top) (aux_lem_16614.1 h)]; simp) (by
      simp only [sub_lie, add_lie, lie_add, b, b'] at a ⊢
      linear_combination (norm := module) a)).1
  rw [← lie_skew, neg_eq_zero] at k
  refine ⟨k, ?_⟩
  rwa [lie_sub, lie_add, T.aux_sym_1303 h (aux_lem_16614.2 T.top), zero_add, sub_eq_zero] at k

theorem AuxNs2322.aux_decl_269 (h : N ∈ ev w 2) : θ (aux_sym_2217 y N) = -aux_sym_2217 y N ∧ ⁅aux_sym_2217 y N, E⁆ = -N ∧ ⁅aux_sym_2217 y N, y - (E + θ E)⁆ = 0 ∧
    ⁅w, aux_sym_2217 y N⁆ = 0 := by
  obtain ⟨a, b⟩ := T.aux_sym_7933 P h
  have c := congrArg θ (T.aux_sym_7933 P (aux_lem_16614.2 T.top)).1
  rw [P.lie, map_sub, map_add, P.fix, P.sq, add_comm, map_zero] at c
  have d := P.aux_sym_5619 (N + θ N) (by rw [map_add, P.sq, add_comm])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← lie_skew, neg_eq_zero, add_lie] at d
    rw [aux_sym_2217, map_smul, P.lie, P.fix, eq_neg_of_add_eq_zero_right d, smul_neg]
  · have := aux_lem_16614.1 h
    rw [T.eq, smul_lie, ← lie_skew, ← lie_skew E, lie_neg] at this
    rw [aux_sym_2217, b, smul_lie, lie_lie, T.aux_sym_1303 h (aux_lem_16614.2 T.top), lie_zero]
    linear_combination (norm := module) (-1 / 2 : ℝ) • this
  · rw [aux_sym_2217, b, smul_lie, lie_lie, a, c]
    simp
  · rw [aux_sym_2217, b, lie_smul, aux_eq_lem_4061 (aux_lem_16614.1 h) (P.aux_eq_lem_9289 (T.aux_sym_191 P) T.top)]
    simp

theorem AuxNs2322.aux_sym_303 : (-2 : ℝ) • E ∈ AuxNs195 κ θ y w 2 := ⟨smul_mem _ _ (aux_lem_16614.2 T.top), fun u hu => by
  have : aux_sym_2217 y ((-2 : ℝ) • E) = w := by
    rw [aux_sym_2217, smul_lie, (T.aux_sym_7933 P (aux_lem_16614.2 T.top)).2, T.eq]
    module
  rw [this]
  simp [aux_lem_16614.1 hu]⟩

variable [FiniteDimensional ℝ G]
theorem AuxNs2322.split {c : ℝ} (c0 : 0 ≤ c) (h : N ∈ AuxNs195 κ θ y w c) : ∃ (r : ℕ) (e : Fin r → G) (t : Fin r → ℝ), p r e ∧ Or θ y e ∧
    (∀ k, c ≤ 2 * (t k - 1) ∧ e k ≠ 0 ∧ e k ∈ ev w 2) ∧ E = ∑ k, e k ∧ N = ∑ k, (-2 * (t k - 1)) • e k ∧
    w = ∑ k, aux_sym_260 e (θ ∘ e) k ∧ aux_sym_2217 y N = ∑ k, (t k - 1) • aux_sym_260 e (θ ∘ e) k ∧
    aux_sym_6353 κ θ (∑ k, (t k)⁻¹ • e k) (∑ k, (t k)⁻¹ • e k) ≤ aux_sym_6353 κ θ E E := by
  obtain ⟨a1, a2, a3, aux_sym_6438⟩ := T.aux_decl_269 P h.1
  have n : θ (w + aux_sym_2217 y N) = -(w + aux_sym_2217 y N) := by rw [map_add, T.aux_sym_191 P, a1, neg_add]
  obtain ⟨r, e, t, -, t0, aux_sym_9551, O, hH⟩ := P.spec _ n
  have lo : ∀ u ∈ ev w 2, (2 + c) * aux_sym_6353 κ θ u u ≤ aux_sym_6353 κ θ ⁅w + aux_sym_2217 y N, u⁆ u := fun u hu => by
    simpa [aux_lem_16614.1 hu, add_mul] using h.2 u hu
  have lo' : ∀ u ∈ ev w 2, u ≠ 0 → ∀ s : ℝ, ⁅w + aux_sym_2217 y N, u⁆ = s • u → 2 + c ≤ s := fun u hu u0 s b =>
    le_of_mul_le_mul_right (by simpa [b, -add_lie] using lo u hu) (P.aux_lt_lem_13 u0)
  have aux_sym_6527 : ∀ k, ⁅w + aux_sym_2217 y N, e k⁆ = (2 * t k) • e k := fun k => hH ▸ O.aux_sym_7598 t k
  have e1 : E = ∑ k, e k := by
    let S := ⨆ s : {s : ℝ // 0 < s}, ev (w + aux_sym_2217 y N) s
    have d1 : E - ∑ k, e k ∈ S := sub_mem (aux_lem_7927 (S := ev w 2) (P := S) (P.aux_sym_5505 n)
      (aux_lem_5741 (by rw [lie_add, lie_self, aux_sym_6438, add_zero]) 2) (fun s x a x0 b => mem_iSup_of_mem
        ⟨s, by linarith [lo' x a x0 s b]⟩ (aux_lem_16614.2 b)) (aux_lem_16614.2 T.top))
      (sum_mem fun k _ => mem_iSup_of_mem ⟨2 * t k, by linarith [(t0 k).1]⟩ (aux_lem_16614.2 (aux_sym_6527 k)))
    have aux_sym_9003 : ∀ (x : G) (s : ℝ), s ≤ 0 → ⁅w + aux_sym_2217 y N, x⁆ = s • x → S ≤ LinearMap.ker (aux_sym_6353 κ θ x) := fun x s a b =>
      iSup_le fun s' z hz => P.aux_sym_8686 n b (aux_lem_16614.1 hz) (a.trans_lt s'.2).ne
    have aux_sym_6212 : S ≤ LinearMap.ker ((aux_sym_6353 κ θ (E - ∑ k, e k)).comp θ) := iSup_le fun s z hz =>
      (P.aux_eq_lem_11920 _ _).trans (aux_sym_9003 _ _ (neg_nonpos.2 s.2.le) (P.aux_eq_lem_9289 n (aux_lem_16614.1 hz)) d1)
    have aux_sym_2337 : aux_sym_6353 κ θ _ _ = 0 := aux_sym_9003 ((y - ∑ j, (e j + θ (e j))) - (y - (E + θ E))) 0 le_rfl (by
      rw [lie_sub, add_lie _ _ (y - (E + θ E)), T.mid, a3, hH, aux_sym_2504.sum_eq_lem_572 (m := 0) (by simpa [-lie_sub] using O.aux_sym_284 P)]
      simp) d1
    have aux_sym_4882 : aux_sym_6353 κ θ _ (θ _) = 0 := aux_sym_6212 d1
    rw [show y - ∑ j, (e j + θ (e j)) - (y - (E + θ E)) = (E - ∑ k, e k) + θ (E - ∑ k, e k) by
      rw [Finset.sum_add_distrib, map_sub, map_sum]; abel, map_add, LinearMap.add_apply, P.aux_eq_lem_11920 (θ _), aux_sym_4882,
      add_zero] at aux_sym_2337
    exact sub_eq_zero.1 (P.aux_eq_zero_lem_1274 aux_sym_2337)
  have e2 : w = ∑ k, aux_sym_260 e (θ ∘ e) k := by simpa [-map_sum, ← e1, T.eq] using O.aux_sym_243 Finset.univ 1 1
  have aux_sym_7858 : ∀ k, e k ∈ ev w 2 := fun k => aux_lem_16614.2 (by simpa [e2, aux_sym_2504.aux_decl_381] using O.aux_sym_7598 1 k)
  have aux_sym_755 : ∀ a : Fin r → ℝ, ⁅w + aux_sym_2217 y N, ∑ k, a k • e k⁆ = ∑ k, (a k * (2 * t k)) • e k := fun a => by
    simp only [lie_sum, lie_smul, aux_sym_6527, smul_smul]
  refine ⟨r, e, t, aux_sym_9551, O, fun k => ⟨by linarith [lo' _ (aux_sym_7858 k) (t0 k).2 _ (aux_sym_6527 k)], (t0 k).2, aux_sym_7858 k⟩, e1, ?_, e2, ?_, ?_⟩
  · have := aux_sym_755 1
    simp only [Pi.one_apply, one_smul, one_mul, ← e1, add_lie, T.top, a2] at this
    simp only [mul_sub, sub_smul, Finset.sum_sub_distrib, neg_mul, neg_smul, Finset.sum_neg_distrib, ← this, mul_one,
      ← Finset.smul_sum, ← e1]
    module
  · simp only [sub_smul, Finset.sum_sub_distrib, one_smul, ← e2]
    exact eq_sub_of_add_eq' hH
  · have k := lo (∑ k, (t k)⁻¹ • e k) (sum_mem fun k _ => smul_mem _ _ (aux_sym_7858 k))
    rw [aux_sym_755] at k
    simp only [mul_left_comm _ (2 : ℝ), fun k => inv_mul_cancel₀ (t0 k).1.ne', mul_one] at k
    rw [← Finset.smul_sum, ← e1, map_smul, LinearMap.smul_apply, smul_eq_mul] at k
    generalize ∑ k, (t k)⁻¹ • e k = v at k ⊢
    have := P.aux_sym_4426 (E - v)
    simp only [map_sub, LinearMap.sub_apply, P.aux_eq_lem_11920 v E] at this
    nlinarith [P.aux_sym_4426 v, P.aux_sym_13 E v, P.aux_sym_4426 E]

theorem AuxNs2322.aux_sym_4775 {c : ℝ} (c0 : 0 < c) (h : N ∈ AuxNs195 κ θ y w c) : N ∈ aux_sym_733 (ev w 2) := fun u hu => by
  obtain ⟨r, e, t, -, O, a1, -, a2, a3, -⟩ := T.split P c0.le h
  have k := O.aux_sym_243 Finset.univ (fun k => -2 * (t k - 1)) fun k => (-2 * (t k - 1))⁻¹
  rw [← a2] at k
  simp only [fun k => mul_inv_cancel₀ (by linarith [(a1 k).1] : -2 * (t k - 1) < 0).ne, one_smul, ← a3] at k
  have m := P.aux_eq_lem_9289 (T.aux_sym_191 P) (x := ∑ k, (-2 * (t k - 1))⁻¹ • e k) (aux_lem_16614.1 (sum_mem fun k _ =>
    smul_mem _ _ (a1 k).2.2))
  generalize θ (∑ k, (-2 * (t k - 1))⁻¹ • e k) = F at k m
  have aux_sym_5336 := aux_lem_16614.1 hu
  have aux_sym_5555 := aux_eq_lem_4061 m aux_sym_5336
  rw [← k, smul_lie, lie_lie] at aux_sym_5336 aux_sym_5555
  rw [T.aux_sym_1303 h.1 hu, lie_zero, sub_zero] at aux_sym_5336
  have aux_sym_3657 : ⁅N, ⁅F, u⁆⁆ = (-1 / 2 : ℝ) • u := by linear_combination (norm := module) (-1 / 4 : ℝ) • aux_sym_5336
  rw [aux_sym_3657, lie_smul] at aux_sym_5555
  have aux_sym_9236 : ⁅N, ⁅F, ⁅F, u⁆⁆⁆ = (-1 / 2 : ℝ) • ⁅F, u⁆ := by linear_combination (norm := module) (-1 / 4 : ℝ) • aux_sym_5555
  refine ⟨(4 : ℝ) • ⁅F, ⁅F, u⁆⁆, ?_⟩
  rw [lie_smul, aux_sym_9236, lie_smul, lie_smul, aux_sym_3657]
  module

theorem AuxNs2322.aux_decl_300 (h : N ∈ AuxNs195 κ θ y w 0) (j : N ∈ aux_sym_733 (ev w 2)) : ∃ c, 0 < c ∧ N ∈ AuxNs195 κ θ y w c := by
  obtain ⟨r, e, t, -, O, a1, -, a2, a3, aux_sym_6438, -⟩ := T.split P le_rfl h
  obtain ⟨c, c0, hc⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (1 : ℝ)) (y := t) fun k =>
    lt_of_le_of_ne (by linarith [(a1 k).1]) fun q => (a1 k).2.1 (P.aux_eq_zero_lem_1274 (by
      obtain ⟨v, aux_sym_6589⟩ := j _ (a1 k).2.2
      have : ⁅N, θ (e k)⁆ = 0 := by
        rw [a2, sum_lie]
        exact Finset.sum_eq_zero fun i _ => (eq_or_ne i k).elim (fun z => by simp [z, ← q]) fun z => by simp [O.aux_sym_2110 i k z]
      rw [AuxStruct67.aux_sym_1750]
      nth_rw 1 [aux_sym_6589]
      rw [P.aux_decl_130, this, map_zero, neg_neg]))
  refine ⟨2 * c, by positivity, h.1, fun u hu => ?_⟩
  have k : 2 * aux_sym_6353 κ θ u u = aux_sym_6353 κ θ ⁅w, u⁆ u := by simp [aux_lem_16614.1 hu]
  have aux_sym_5555 := fun i => P.aux_le_lem_128 (T.aux_sym_1303 (a1 i).2.2 hu)
  rw [mul_right_comm, k, aux_sym_6438, a3]
  simp only [sum_lie, map_sum, LinearMap.sum_apply, Finset.sum_mul, smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_le_sum fun i _ => (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (by linarith [hc i]) (aux_sym_5555 i))

theorem AuxNs2322.up {E' w' : G} (T' : AuxNs2322 θ y E' w') (le : ev w 2 ≤ ev w' 2) (h : N ∈ AuxNs195 κ θ y w 0) : N ∈ AuxNs195 κ θ y w' 0 := by
  obtain ⟨r, e, t, -, O, a1, -, -, -, aux_sym_6438, -⟩ := T.split P le_rfl h
  refine ⟨le h.1, fun u hu => ?_⟩
  rw [zero_mul, aux_sym_6438]
  simp only [sum_lie, map_sum, LinearMap.sum_apply, smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [(a1 i).1]) (P.aux_le_lem_128 (T'.aux_sym_1303 (le (a1 i).2.2) hu))

omit T in
theorem aux_mem_lem_2331 {c : ℝ} (c0 : 0 < c) (h : N ∈ AuxNs195 κ θ y w c) {N' : G} (m : N' ∈ ev w 2)
    (d : 16 * (aux_sym_6353 κ θ (N' - N) (N' - N) * aux_sym_6353 κ θ y y) < c ^ 2) : N' ∈ AuxNs195 κ θ y w (c / 2) := ⟨m, fun u hu => by
  have a := h.2 u hu
  have e : aux_sym_6353 κ θ ⁅aux_sym_2217 y N', u⁆ u = aux_sym_6353 κ θ ⁅aux_sym_2217 y N, u⁆ u + 2 * aux_sym_6353 κ θ ⁅⁅N' - N, y⁆, u⁆ u := by
    simp only [aux_sym_2217, smul_lie, sub_lie, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    ring
  have u0 := P.aux_sym_4426 u
  have b := (P.aux_sym_13 ⁅⁅N' - N, y⁆, u⁆ u).trans (mul_le_mul_of_nonneg_right ((P.aux_decl_381 _ _).trans
    (mul_le_mul_of_nonneg_right (P.aux_decl_381 _ _) u0)) u0)
  have := abs_le_of_sq_le_sq' (b.trans (show _ ≤ (c / 4 * aux_sym_6353 κ θ u u) ^ 2 by nlinarith [mul_nonneg u0 u0])) (by positivity)
  linarith [this.1]⟩
end

end aux_sym_6671.N.A
