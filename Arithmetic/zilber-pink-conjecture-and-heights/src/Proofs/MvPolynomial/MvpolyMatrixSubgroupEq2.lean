import Proofs.MvPolynomial.MvpolyMatrixSubgroup13
import Proofs.MvPolynomial.MvpolyMatrixComplex105
import Proofs.MvPolynomial.MvpolyComplexFinset8
import Proofs.MvPolynomial.MvpolySubfieldComplexIff
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq16

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.T
open MvPolynomial Filter Topology Set Function aux_sym_6671 aux_sym_6671.aux_sym_2902.aux_sym_6279 AuxNs1671 AuxNs1671.AuxNs6218 AuxNs1671.T AuxNs1671.M aux_sym_4729.U
open aux_sym_9078 (aux_sym_5591 aux_sym_3628)
open aux_sym_9078.F (aux_sym_223 aux_sym_4243 AuxNs504 aux_sym_138)
open aux_sym_2832 (co aux_sym_10858 AuxNs3229 DetComplexDerivStruct)
open AuxNs1671.AuxNs2628 (aux_lem_7253 aux_lem_29024 aux_lem_28525 aux_lem_28682)
variable {g r j M : ℕ}

theorem aux_lem_276 (x : AuxStruct44) {D : AuxStruct54} (aux_sym_9946 : 3 ∣ M) (j : ℕ) : ∀ (E : AuxStruct54) (e : Fin j × Fin D.n ≃ Fin E.n), AuxNs3972.aux_sym_4191 e →
    (∀ w (f : Fin j → aux_sym_3583 D.n ℝ → ℂ), (∀ i, D.AuxStruct153 M w (f i)) → ∃ F, E.AuxStruct153 M w F ∧ ∀ p, F (AuxNs3972.aux_sym_3452 e p) = ∏ i, f i (p i)) ∧
    ∀ δ : Fin j → aux_sym_5527 D.n, (∀ i, δ i ∈ D.aux_sym_5807 M) → ∃ η ∈ E.aux_sym_5807 M, ∀ p, aux_sym_47 η (AuxNs3972.aux_sym_3452 e p) = AuxNs3972.aux_sym_3452 e fun i => aux_sym_47 (δ i) (p i) := by
  induction j with
  | zero =>
    intro E e _
    have := e.symm.isEmpty
    exact ⟨fun w f _ => ⟨1, ⟨(aux_sym_10665.P.aux_sym_10006 E).one_mem, fun γ _ y _ => by simp [AuxStruct54.aux_sym_9256]⟩, fun _ => rfl⟩,
      fun _ _ => ⟨1, one_mem _, fun _ => Subsingleton.elim _ _⟩⟩
  | succ j ih =>
    intro E' e' h'
    obtain ⟨E, e, h⟩ := AuxNs3972.aux_sym_9569 D j
    obtain ⟨a, b⟩ := ih E e h
    have h := h.aux_sym_10405.2 h'
    refine ⟨fun w f u => ?_, fun δ u => ?_⟩
    · obtain ⟨F, v, q⟩ := a w (Fin.tail f) fun i => u _
      refine ⟨fun z => f 0 (fun i => z (((AuxNs3972.aux_sym_13 e).trans e') (.inl i))) * F fun i => z (((AuxNs3972.aux_sym_13 e).trans e') (.inr i)),
        ⟨aux_sym_10665.P.aux_sym_9876 ((aux_sym_10665.P.aux_sym_10006 E').mul_mem (mem_of_complex_lem_82 h x.ch (u 0).1) (mem_of_complex_lem_200 h x.ch v.1)) fun _ _ => rfl, fun γ k z m => ?_⟩,
        fun p => ?_⟩
      · obtain ⟨α, s, β, t, rfl⟩ := (aux_iff_lem_81 h x.lv aux_sym_9946 γ).1 k
        obtain ⟨y, y', rfl⟩ := aux_sym_1815 ((AuxNs3972.aux_sym_13 e).trans e') z
        obtain ⟨c, c'⟩ := (aux_iff_lem_1557 h y y').1 m
        beta_reduce
        rw [aux_eq_lem_1239, aux_eq_lem_4363, aux_eq_lem_14707, aux_eq_lem_4363, aux_eq_lem_14707, aux_lem_32126, complex_eq_lem_499 h x.ch c c', (u 0).2 α s y c, v.2 β t y' c']
        ring
      · beta_reduce
        rw [AuxNs3972.aux_eq_lem_11025 e, aux_eq_lem_4363, aux_eq_lem_14707, q, Fin.prod_univ_succ]; rfl
    · obtain ⟨η, v, q⟩ := b (Fin.tail δ) fun i => u _
      exact ⟨_, (aux_iff_lem_81 h x.lv aux_sym_9946 _).2 ⟨_, u 0, η, v, rfl⟩, fun p => by rw [AuxNs3972.aux_eq_lem_11025 e, AuxNs3972.aux_eq_lem_11025 e, aux_eq_lem_1239, q]; rfl⟩

theorem continuous_lem_9 : ∀ j, Continuous (aux_sym_2832.aux_sym_604.aux_sym_3452 (g := g) (r := r) j)
  | 0 => continuous_const
  | j + 1 => (((continuous_lem_9 j).comp (continuous_pi fun i => continuous_apply i.castSucc)).matrix_fromBlocks continuous_const continuous_const
      (continuous_apply (Fin.last j))).matrix_reindex (aux_sym_2832.aux_sym_6586 _ _ g r) (aux_sym_2832.aux_sym_6586 _ _ g r)
theorem aux_mem_lem_1202 (aux_sym_1749 : aux_sym_2832.aux_sym_604.aux_sym_4553) (j) (T : Fin j → aux_sym_3628 (g + r)) (h : ∀ i, T i ∈ aux_sym_10858 g r) : aux_sym_2832.aux_sym_604.aux_sym_3452 j T ∈ aux_sym_10858 (g * j) (r * j) :=
  ((aux_sym_1749 g r j 0).1.choose_spec T h).1
variable (a : AuxStruct182) (aux_sym_1749 : aux_sym_2832.aux_sym_604.aux_sym_4553)
include a
include aux_sym_1749 in
theorem matrix_eq_lem_11 : ∀ j (γ : Fin j → aux_sym_9078.aux_sym_5458 (g + r)), (∀ i, AuxNs3229 (γ i)) → ∃ β : aux_sym_9078.aux_sym_5458 (g * j + r * j), AuxNs3229 β ∧
    ∀ T, (∀ i, T i ∈ aux_sym_10858 g r) → aux_sym_9078.aux_sym_47 β.1 (aux_sym_2832.aux_sym_604.aux_sym_3452 j T) = aux_sym_2832.aux_sym_604.aux_sym_3452 j fun i => aux_sym_9078.aux_sym_47 (γ i).1 (T i)
  | 0, _, _ => ⟨1, fun _ => Matrix.one_mulVec _, fun _ _ => Matrix.ext fun i => i.elim0⟩
  | j + 1, γ, u => by
    obtain ⟨β, v, q⟩ := matrix_eq_lem_11 j (Fin.init γ) fun _ => u _
    obtain ⟨δ, w, -, k⟩ := (a.l.fld_172 (g * j) (r * j) g r).2.1 β _ v (u (Fin.last j))
    exact ⟨δ, w, fun T m => (k _ (aux_mem_lem_1202 aux_sym_1749 j _ fun _ => m _) _ (m _)).trans (congrArg (aux_sym_2832.aux_sym_2836 · _) (q _ fun _ => m _))⟩
variable (m0 : 0 < M) (aux_sym_1112 : 2 ∣ M)
include m0 aux_sym_1112
theorem aux_ne_zero_lem_848 {T : aux_sym_3628 (g + r)} (m : T ∈ aux_sym_10858 g r) : ∃ c, co M T (none, c) ≠ 0 := by
  obtain ⟨c, u⟩ := ne_iff.1 ((a.b.aux_sym_5275 g M m0 aux_sym_1112 (aux_sym_2832.aux_sym_358 T) m.2).1 ((aux_sym_2832.aux_sym_4028 T).mulVec fun j => aux_sym_2832.aux_sym_317 none j))
  refine ⟨c, ?_⟩
  rw [(((a.b.hB1 g r).1 T m).2.2.2 M (none, c)).1, aux_sym_9078.ex]
  exact mul_ne_zero u (Complex.exp_ne_zero _)
include aux_sym_1749 in
theorem complex_ne_zero_lem_77 : ∀ j (T₀ : Fin j → aux_sym_3628 (g + r)), (∀ i, T₀ i ∈ aux_sym_10858 g r) → ∀ i, ∃ μ : (Fin j → aux_sym_3628 (g + r)) → ℂ, μ T₀ ≠ 0 ∧
    ∀ k, ∃ k', ∀ T, (∀ i, T i ∈ aux_sym_10858 g r) → co M (aux_sym_2832.aux_sym_604.aux_sym_3452 j T) k' = μ T * co M (T i) k
  | 0, _, _, i => i.elim0
  | j + 1, T₀, u, i => by
    obtain ⟨π₁, π₂, h1, h2⟩ := (a.b.hB1 g r).2 (g * j) (r * j) M
    have h : ∀ T : Fin (j + 1) → aux_sym_3628 (g + r), (∀ i, T i ∈ aux_sym_10858 g r) → ∀ k, co M (aux_sym_2832.aux_sym_604.aux_sym_3452 (j + 1) T) k =
      co M (aux_sym_2832.aux_sym_604.aux_sym_3452 j (Fin.init T)) (π₁ k) * co M (T (Fin.last j)) (π₂ k) := fun T m => h1 _ (aux_mem_lem_1202 aux_sym_1749 j _ fun _ => m _) _ (m _)
    cases i using Fin.lastCases with
    | last =>
      obtain ⟨c, v⟩ := aux_ne_zero_lem_848 a m0 aux_sym_1112 (aux_mem_lem_1202 aux_sym_1749 j (Fin.init T₀) fun _ => u _)
      exact ⟨fun T => co M (aux_sym_2832.aux_sym_604.aux_sym_3452 j (Fin.init T)) (none, c), v, fun k => (h2 (none, c) k (.inl rfl)).imp fun k' w T m => by
        rw [h T m, w.1, w.2]⟩
    | cast i =>
      obtain ⟨c, v⟩ := aux_ne_zero_lem_848 a m0 aux_sym_1112 (u (Fin.last j))
      obtain ⟨μ, n, q⟩ := complex_ne_zero_lem_77 j (Fin.init T₀) (fun _ => u _) i
      refine ⟨fun T => μ (Fin.init T) * co M (T (Fin.last j)) (none, c), mul_ne_zero n v, fun k => ?_⟩
      obtain ⟨k₁, q⟩ := q k
      exact (h2 k₁ (none, c) (.inr rfl)).imp fun k' w T m => by rw [h T m, w.1, w.2, q (Fin.init T) fun _ => m _, mul_right_comm]; rfl
omit aux_sym_1112

variable (x : AuxStruct44) {B : AuxNs6218 g} {κ : Type} [Fintype κ] {θ : aux_sym_3583 B.D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {𝒮 : Finset (Finset (aux_sym_9078.aux_sym_6119 g M))}
  (aux_sym_9404 : DetComplexDerivStruct g r M 𝒮) (b : B.D.Base M θ 𝒯)
include x
omit m0 in
theorem aux_sym_5080 {N γ δ} (u : AuxNs3229 γ) (v : δ ∈ B.D.aux_sym_5807 N) {p} (h : p ∈ B.X r) : aux_sym_192 γ δ p ∈ B.X r :=
  ⟨aux_sym_2832.aux_sym_9938 a.G a.l u h.1, AuxStruct23.aux_sym_9938 x.lv v h.2⟩
include aux_sym_9404 b
omit m0 in
theorem aux_decl_489 {γ δ} (u : AuxNs3229 γ) (v : δ ∈ B.D.aux_sym_5807 1) : AuxNs504 (B.X r) (aux_sym_4243 (AuxNs6218.aux_sym_2838 (co M) θ)) fun p z => p ∈ B.X r ∧ z = aux_sym_192 γ δ p := by
  have fwd : ∀ {γ δ}, AuxNs3229 γ → δ ∈ B.D.aux_sym_5807 1 → ∀ f ∈ aux_sym_4243 (AuxNs6218.aux_sym_2838 (co M) θ), ∃ f' ∈ aux_sym_4243 (AuxNs6218.aux_sym_2838 (co M) θ), ∀ p ∈ B.X r,
      f p = 0 ↔ f' (aux_sym_192 γ δ p) = 0 := by
    rintro γ δ u v _ ⟨n, P, hP, -, rfl⟩
    obtain ⟨e, e0, m⟩ := aux_sym_9404.mono
    obtain ⟨π, ζ, h1, -, h3⟩ := m γ u
    obtain ⟨G, g1, g2⟩ := aux_sym_378 x b v
    refine ⟨_, ⟨_, bind₁ (fun i => C (ζ i.1)⁻¹ * rename ((i.1.1, π i.1.1 i.1.2), ·) (G i.2)) P,
      hP.aeval _ fun i => (g1 i.2).rename_isHomogeneous.C_mul _, fun _ => trivial, rfl⟩, fun p w => ?_⟩
    obtain ⟨s, -, hs⟩ := h3 _ w.1
    have h : aux_sym_5591 (co M p.1) fun i => (ζ i)⁻¹ * co M (aux_sym_9078.aux_sym_47 γ.1 p.1) (i.1, π i.1 i.2) :=
      ⟨s, fun z => aux_sym_2832.C.aux_lem_29386 aux_sym_9404 (aux_sym_2832.aux_sym_9938 a.G a.l u w.1) (funext fun i => by simpa [z] using hs (i.1, (π i.1).symm i.2)),
        funext fun i => by
          rw [inv_mul_eq_iff_eq_mul₀ fun z => by simpa [z, e0.ne'] using h1 i, hs, Pi.smul_apply, smul_eq_mul]; ring⟩
    refine (aux_sym_3067 hP (of_complex_lem_365 h (g2 _ w.2))).symm.trans (Eq.congr_left ((aux_sym_2832.eval_eq_lem_132 _ _ _).trans
      (congrArg (eval · P) (funext fun i => ?_))).symm)
    rw [map_mul, eval_C, aux_sym_5862, mul_assoc]
    exact congrArg _ ((aux_eq_lem_11194 (g1 i.2) _ _ _).trans (by rw [pow_one]; rfl))
  have u' := aux_sym_2832.aux_lem_7420 a.l u
  exact ⟨fun p z h => ⟨h.1, h.2 ▸ aux_sym_5080 a x u v h.1⟩, fun p h => ⟨_, h, rfl⟩, fun p h => ⟨_, aux_sym_5080 a x u' (inv_mem v) h, by
    simpa only [inv_inv] using (aux_lem_25809 a u' δ⁻¹ h).symm⟩, fun f h => (fwd u v f h).imp fun f' y => ⟨y.1, fun p z h => h.2 ▸ y.2 p h.1⟩,
    fun f h => (fwd u' (inv_mem v) f h).imp fun f' y => ⟨y.1, fun p z h => by rw [h.2, y.2 _ (aux_sym_5080 a x u v h.1), aux_lem_25809 a u δ h.1]⟩⟩
theorem aux_lem_31271 {W : Set (B.P r)} (c : aux_sym_223 (B.X r) (aux_sym_4243 (AuxNs6218.aux_sym_2838 (co M) θ)) W) :
    {Y | ∃ γ, AuxNs3229 γ ∧ ∃ δ ∈ B.D.aux_sym_5807 1, Y = aux_sym_192 γ δ '' W}.Finite := by
  obtain ⟨G, hG⟩ := aux_sym_9404.fin
  have := ((x.idx B.D).1 M m0).2
  have s := (aux_sym_9434.1 c).1
  have k : ∀ {γ γ' δ δ'}, AuxNs3229 γ' → γ'⁻¹ * γ ∈ aux_sym_2832.aux_sym_5353 g r M → δ'⁻¹ * δ ∈ B.D.aux_sym_5807 M → aux_sym_192 γ δ '' W ⊆ aux_sym_192 γ' δ' '' W := by
    rintro γ γ' δ δ' u v w _ ⟨p, m, rfl⟩
    have o := aux_sym_5080 a x (aux_sym_2832.aux_sym_9218 a.l v) w (s m)
    exact ⟨_, aux_mem_lem_1626 c m o ((AuxNs1671.AuxNs2628.aux_decl_321 aux_sym_9404 b (s m) o).2 ⟨_, v, _, w, p, rfl, rfl⟩), by
      rw [← aux_lem_29333 a (aux_sym_2832.aux_sym_9218 a.l v) u _ _ (s m), mul_inv_cancel_left, mul_inv_cancel_left]⟩
  refine ((G.finite_toSet.prod (finite_univ (α := B.D.aux_sym_5807 1 ⧸ (B.D.aux_sym_5807 M).subgroupOf (B.D.aux_sym_5807 1)))).image
    fun t => aux_sym_192 t.1 t.2.out.1 '' W).subset ?_
  rintro _ ⟨γ, u, δ, v, rfl⟩
  obtain ⟨γ', m, u', w⟩ := (hG γ u).2
  have w' := QuotientGroup.out_eq' (s := (B.D.aux_sym_5807 M).subgroupOf (B.D.aux_sym_5807 1)) (QuotientGroup.mk ⟨δ, v⟩)
  have aux_sym_3055 := QuotientGroup.eq.1 w'
  have aux_sym_2416 := QuotientGroup.eq.1 w'.symm
  exact ⟨(γ', QuotientGroup.mk ⟨δ, v⟩), ⟨m, trivial⟩, (k u (by simpa using inv_mem w) aux_sym_2416).antisymm (k u' w aux_sym_3055)⟩

omit m0 aux_sym_9404 b
omit a x in
theorem prod_eq_of_complex_lem_10 {A ι : Type} {φ : A → ι → ℂ} {p : Fin j → A} {c : Fin j → ι} (h : ∏ i, φ (p i) (c i) ≠ 0) (i t) :
    aux_sym_138 (fun (p : Fin j → A) (c : Fin j → ι) => ∏ i, φ (p i) (c i)) c p (update c i t) = aux_sym_138 φ (c i) (p i) t := by
  have := AuxNs3972.aux_sym_2698 (fun i => φ (p i)) c i (c i)
  rw [update_eq_self] at this
  rw [aux_sym_138, AuxNs3972.aux_sym_2698 fun i => φ (p i), this]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul (this ▸ h))

end AuxNs5875.T
