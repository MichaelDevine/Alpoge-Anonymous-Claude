import Proofs.MvPolynomial.MvpolyMatrixComplexEq26
import Proofs.MvPolynomial.MvpolyMatrixSubgroupEq
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly19

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_4729.U.AuxNs3972
open aux_sym_6671 aux_sym_6671.aux_sym_2902.aux_sym_6279 Matrix MvPolynomial Function
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_4243)
variable {D E E' : AuxStruct54} {j : ℕ} {κ : Type}
section
variable (u : Fin j → κ → ℂ) (c : Fin j → κ)
theorem aux_sym_2698 (i t) : ∏ l, u l (update c i t l) = (∏ l ∈ Finset.univ.erase i, u l (c l)) * u i t := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l m => by rw [update_of_ne (Finset.ne_of_mem_erase m)])
theorem aux_sym_10299 (c' : Fin j → κ) : (∏ l, u l (c' l)) * (∏ l, u l (c l)) ^ j = (∏ l, u l (c l)) * ∏ i, ∏ l, u l (update c i (c' i) l) := by
  rw [← Finset.prod_mul_distrib, ← Fin.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [aux_sym_2698, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]; ring
variable {u}
theorem aux_sym_187 {v : Fin j → κ → ℂ} (h : ∀ i, aux_sym_5591 (u i) (v i)) : aux_sym_5591 (fun c : Fin j → κ => ∏ i, u i (c i)) fun c => ∏ i, v i (c i) := by
  choose s n h using h
  exact ⟨∏ i, s i, Finset.prod_ne_zero_iff.2 fun i _ => n i, funext fun c => by simp [h, Finset.prod_mul_distrib]⟩
end
theorem aux_decl_200 [Fintype κ] {A B : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯} (m : aux_sym_9078.F.AuxNs400 X θ 𝒯) {Y : Set B} {π : B → Fin j → A}
    (h : ∀ z ∈ Y, ∀ i, π z i ∈ X) (h' : ∀ p, (∀ i, p i ∈ X) → ∃ z ∈ Y, π z = p) :
    ∃ h_step_53088, aux_sym_9078.F.AuxNs400 Y (fun z (c : Fin j → κ) => ∏ i, θ (π z i) (c i)) h_step_53088 := by
  classical
  refine ⟨Finset.univ.image fun p : (Fin j → κ) × (Fin j → 𝒯) => insert p.1 (Finset.univ.biUnion fun i => (p.2 i).1.image (update p.1 i)),
    fun z a => ?_, fun z a => ?_, ?_⟩
  · choose c n using fun i => ne_iff.1 (m.ne _ (h z a i))
    exact ne_iff.2 ⟨c, Finset.prod_ne_zero_iff.2 fun i _ => n i⟩
  · choose c n using fun i => ne_iff.1 (m.ne _ (h z a i))
    choose T t k using fun i => m.aux_sym_4076 _ (h z a i)
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (c, fun i => ⟨T i, t i⟩)), Finset.prod_ne_zero_iff.2 fun d o => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image] at o
    rcases o with rfl | ⟨i, -, s, o, rfl⟩
    · exact Finset.prod_ne_zero_iff.2 fun i _ => n i
    · rw [aux_sym_2698 fun i => θ (π z i)]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n i) (Finset.prod_ne_zero_iff.1 (k i) s o)
  · rintro x - ⟨_, o, k⟩ r
    obtain ⟨⟨c, T⟩, -, rfl⟩ := Finset.mem_image.1 o
    rw [Finset.prod_ne_zero_iff] at k
    have n := k c (Finset.mem_insert_self _ _)
    choose p a s s0 hs using fun i => m.image (x ∘ update c i) (ne_iff.2 ⟨c i, by simpa using n⟩)
      ⟨_, (T i).2, Finset.prod_ne_zero_iff.2 fun t o => k _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ o⟩))⟩ fun l P q v => (eval_rename _ _ _).symm.trans
      (r l _ q.rename_isHomogeneous fun z b => by
        rw [eval_rename, show (fun c : Fin j → κ => ∏ i, θ (π z i) (c i)) ∘ update c i = (∏ l ∈ Finset.univ.erase i, θ (π z l) (c l)) • θ (π z i) from
          _root_.funext (aux_sym_2698 (fun i => θ (π z i)) c i), aux_sym_4804.aux_lem_5346 q, v _ (h z b i), mul_zero])
    obtain ⟨z, b, rfl⟩ := h' p a
    refine ⟨z, b, x c * (∏ i, s i) / x c ^ j, div_ne_zero (mul_ne_zero n (Finset.prod_ne_zero_iff.2 fun i _ => s0 i)) (pow_ne_zero _ n),
      _root_.funext fun d => ?_⟩
    have q := IsHomogeneous.prod Finset.univ _ _ fun i _ => isHomogeneous_X ℂ (update c i (d i))
    rw [Fin.sum_const, smul_eq_mul, mul_one] at q
    have := r _ _ (((isHomogeneous_X ℂ d).mul (isHomogeneous_X_pow c j)).sub ((isHomogeneous_X ℂ c).mul q)) fun z _ => by simp only [map_sub, map_mul, map_pow, map_prod, eval_X, aux_sym_10299 (fun i => θ (π z i)), sub_self]
    simp only [map_sub, map_mul, map_pow, map_prod, eval_X, sub_eq_zero, show ∀ i, x (update c i (d i)) = s i * θ (π z i) (d i) from
      fun i => congrFun (hs i) _, Finset.prod_mul_distrib] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_assoc, ← this, mul_div_cancel_right₀ _ (pow_ne_zero _ n)]
theorem aux_sym_3969 [Fintype κ] {m : ℕ} {Q : MvPolynomial κ ℂ} {R : MvPolynomial (Fin j → κ) ℂ} (q : Q.IsHomogeneous m) (r : R.IsHomogeneous m) :
    ∃ H : MvPolynomial (Fin (j + 1) → κ) ℂ, H.IsHomogeneous m ∧
      ∀ x x', eval (fun c => x (c 0) * x' (Fin.tail c)) H = eval x Q * eval x' R := by
  obtain ⟨ι, _, c, a, h⟩ := aux_sym_2902.AuxNs2664.aux_sym_1319 q
  obtain ⟨ι', _, c', a', h'⟩ := aux_sym_2902.AuxNs2664.aux_sym_1319 r
  obtain ⟨H, k, e⟩ := aux_sym_2902.AuxNs2664.aux_sym_9205 (fun p : ι × ι' => c p.1 * c' p.2) fun p l => (Fin.cons (a p.1 l) (a' p.2 l) : Fin (j + 1) → κ)
  refine ⟨H, k, fun x x' => ?_⟩
  simp only [e, h, h', Fin.cons_zero, Fin.tail_cons, Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.prod_mul_distrib, mul_mul_mul_comm]

section
variable (e : Fin j × Fin D.n ≃ Fin E.n)
def aux_sym_3452 {R : Type} (p : Fin j → aux_sym_3583 D.n R) : aux_sym_3583 E.n R := fun k => p (e.symm k).1 (e.symm k).2
def aux_sym_4191 : Prop := (∀ (R : Type) [CommRing R] x y, ad E.L R (aux_sym_3452 e x) *ᵥ aux_sym_3452 e y = aux_sym_3452 e fun i => ad D.L R (x i) *ᵥ y i) ∧
  (∀ p, aux_sym_3452 e p ∈ E.X ↔ ∀ i, p i ∈ D.X) ∧ E.y₀ = aux_sym_3452 e fun _ => D.y₀
def aux_sym_178 (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (z : aux_sym_3583 E.n ℝ) (c : Fin j → κ) : ℂ := ∏ i, θ (fun a => z (e (i, a))) (c i)
theorem aux_eq_lem_5667 {R : Type} (p : Fin j → aux_sym_3583 D.n R) (i a) : aux_sym_3452 e p (e (i, a)) = p i a := by simp [aux_sym_3452]
theorem aux_eq_lem_853 {R : Type} (z : aux_sym_3583 E.n R) : ∃ p, z = aux_sym_3452 e p := ⟨fun i a => z (e (i, a)), funext fun k => by simp [aux_sym_3452]⟩
theorem prod_eq_of_complex_lem_11 (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (p) : aux_sym_178 e θ (aux_sym_3452 e p) = fun c => ∏ i, θ (p i) (c i) := funext fun c => by simp only [aux_sym_178, aux_eq_lem_5667]
theorem aux_sym_4191.c (h : aux_sym_4191 e) (k l m) : E.L.c k l m = 0 ∨ ∃ a b d, E.L.c k l m = D.L.c a b d := by
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective k
  obtain ⟨⟨i', b⟩, rfl⟩ := e.surjective l
  obtain ⟨⟨i'', d⟩, rfl⟩ := e.surjective m
  have s : ∀ i a, aux_sym_3452 e (Pi.single i (Pi.single a (1 : ℤ))) = Pi.single (e (i, a)) 1 := fun i a => funext (e.surjective.forall.2 fun p => by
    rw [aux_eq_lem_5667]; simp only [Pi.single_apply, ite_apply, EmbeddingLike.apply_eq_iff_eq, Prod.ext_iff, ite_and, Pi.zero_apply])
  have t : ∀ {n} (L : MatrixSumStruct n) a b d, (ad L ℤ (Pi.single a 1) *ᵥ Pi.single d 1) b = L.c a b d := fun L a b d => by
    simp [ad, Pi.single_apply, -zsmul_eq_mul]
  have := congrFun (h.1 ℤ (Pi.single i (Pi.single a 1)) (Pi.single i'' (Pi.single d 1))) (e (i', b))
  rw [s, s, t, aux_eq_lem_5667] at this
  by_cases o : i' = i
  · by_cases o' : i' = i''
    · exact .inr ⟨a, b, d, by rw [this, ← o, ← o', Pi.single_eq_same, Pi.single_eq_same, t]⟩
    · exact .inl (by rw [this, Pi.single_eq_of_ne o', mulVec_zero]; rfl)
  · exact .inl (by rw [this, Pi.single_eq_of_ne o, L.aux_eq_zero_lem_1359, zero_mulVec]; rfl)
def aux_sym_13 : Fin D.n ⊕ Fin E.n ≃ Fin (j + 1) × Fin D.n where
  toFun := Sum.elim (fun a => (0, a)) fun k => ((e.symm k).1.succ, (e.symm k).2)
  invFun p := Fin.cases (.inl p.2) (fun i => .inr (e (i, p.2))) p.1
  left_inv := by rintro (a | k) <;> simp
  right_inv := by rintro ⟨i, a⟩; cases i using Fin.cases <;> simp
variable (e' : Fin (j + 1) × Fin D.n ≃ Fin E'.n)
theorem aux_eq_lem_11025 {R : Type} (p : Fin (j + 1) → aux_sym_3583 D.n R) : aux_sym_3452 e' p = aux_sym_5035 ((aux_sym_13 e).trans e') (p 0) (aux_sym_3452 e (Fin.tail p)) :=
  aux_eq_lem_13111 ((aux_sym_13 e).trans e') (fun _ => by rw [aux_eq_lem_15578]; exact aux_eq_lem_5667 _ _ _ _) fun _ => by rw [aux_eq_lem_15578]; exact aux_eq_lem_5667 _ _ _ _
theorem aux_eq_lem_7808 {R : Type} (x : aux_sym_3583 D.n R) (p) : aux_sym_5035 ((aux_sym_13 e).trans e') x (aux_sym_3452 e p) = aux_sym_3452 e' (Fin.cons x p) := (aux_eq_lem_11025 e e' (Fin.cons x p)).symm
variable {e e'}
theorem aux_sym_4191.aux_sym_10405 (h : aux_sym_4191 e) : aux_sym_2902.auxDef_688 ((aux_sym_13 e).trans e') ↔ aux_sym_4191 e' := by
  refine ⟨fun k => ⟨fun R _ x y => ?_, fun p => ?_, ?_⟩, fun k => ⟨fun R _ x x' => toLin'.injective (LinearMap.ext fun y => ?_), fun x x' => ?_, ?_⟩⟩
  · rw [aux_eq_lem_11025 e, aux_eq_lem_11025 e, aux_eq_lem_11025 e, aux_eq_lem_15649 k, h.1]; rfl
  · rw [aux_eq_lem_11025 e, aux_iff_lem_1557 k, h.2.1, Fin.forall_fin_succ]; rfl
  · rw [aux_eq_lem_11025 e, aux_eq_lem_15168 k, h.2.2]; rfl
  · obtain ⟨y, y', rfl⟩ := aux_sym_1815 ((aux_sym_13 e).trans e') y
    obtain ⟨p, rfl⟩ := aux_eq_lem_853 e x'
    obtain ⟨q, rfl⟩ := aux_eq_lem_853 e y'
    rw [toLin'_apply, toLin'_apply, aux_eq_lem_1738, aux_eq_lem_2886, aux_lem_780, aux_eq_lem_7808, aux_eq_lem_7808, k.1, aux_eq_lem_11025 e, h.1]; rfl
  · obtain ⟨p, rfl⟩ := aux_eq_lem_853 e x'
    rw [aux_lem_780, aux_eq_lem_7808, k.2.1, h.2.1, Fin.forall_fin_succ]; rfl
  · rw [k.2.2, aux_eq_lem_11025 e, h.2.2]; rfl
end
theorem aux_sym_9569 (D : AuxStruct54) (j : ℕ) : ∃ (E : AuxStruct54) (e : Fin j × Fin D.n ≃ Fin E.n), aux_sym_4191 e := by
  induction j with
  | zero =>
    have m : (0 : aux_sym_3583 0 ℝ) ∈ aux_sym_8060 ⟨Fin.elim0, (·.elim0), (·.elim0)⟩ := ⟨Subsingleton.elim _ _, by convert PosDef.one (n := Fin 0) (R := ℝ); exact Subsingleton.elim _ _⟩
    exact ⟨⟨0, _, 0, m⟩, Equiv.equivOfIsEmpty _ (Fin 0), fun _ _ _ _ => funext (·.elim0),
      fun p => ⟨fun _ => (·.elim0), fun _ => Set.mem_of_eq_of_mem (funext (·.elim0)) (mem_connectedComponentIn m)⟩, funext (·.elim0)⟩
  | succ j ih =>
    obtain ⟨E, e, h⟩ := ih
    obtain ⟨E', ε, k⟩ := aux_decl_266 D E
    exact ⟨E', (aux_sym_13 e).symm.trans ε, h.aux_sym_10405.1 (by rwa [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans])⟩

variable (ch : N.aux_sym_8136) (cn : aux_sym_10665.auxDef_10560) (lv : F.aux_sym_3085) [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {k M : ℕ} (aux_sym_9946 : 3 ∣ M)
include ch cn lv aux_sym_9946
theorem aux_decl_130 (aux_sym_4002 : ∀ m f, D.AuxStruct153 M (k * m) f → ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous m ∧ ∀ y ∈ D.X, f y = eval (θ y) P) (j : ℕ) :
    ∀ (E : AuxStruct54) (e : Fin j × Fin D.n ≃ Fin E.n), aux_sym_4191 e → (∀ i, ∀ g ∈ D.aux_sym_4913, (fun z : aux_sym_3583 E.n ℝ => g fun a => z (e (i, a))) ∈ E.aux_sym_4913) ∧
      (∀ m f, E.AuxStruct153 M (k * m) f → ∃ P : MvPolynomial _ ℂ, P.IsHomogeneous m ∧ ∀ z ∈ E.X, f z = eval (aux_sym_178 e θ z) P) ∧
      ∀ p q, aux_sym_3452 e q ∈ aux_sym_1032 (E.aux_sym_5807 M) {aux_sym_3452 e p} ↔ ∀ i, q i ∈ aux_sym_1032 (D.aux_sym_5807 M) {p i} := by
  induction j with
  | zero =>
    intro E e _
    have := e.symm.isEmpty
    exact ⟨(·.elim0), fun m f _ => ⟨C (f 0) * X default ^ m, (isHomogeneous_X_pow _ _).C_mul _, fun z _ => by simp [aux_sym_178, Subsingleton.elim z 0]⟩,
      fun p q => ⟨fun _ => (·.elim0), fun _ => ⟨1, one_mem _, _, rfl, Subsingleton.elim _ _⟩⟩⟩
  | succ j ih =>
    intro E' e' h'
    obtain ⟨E, e, h⟩ := aux_sym_9569 D j
    obtain ⟨a, b, c⟩ := ih E e h
    have h := h.aux_sym_10405.2 h'
    refine ⟨fun i g m => ?_, fun m f u => ?_, fun p q => ?_⟩
    · cases i using Fin.cases with
      | zero => exact mem_of_complex_lem_82 h ch m
      | succ i => simpa [aux_sym_13] using mem_of_complex_lem_200 h ch (a i g m)
    · obtain ⟨N, Q, R, ho, q⟩ := aux_sym_4804.aux_sym_6831 D.X E.X θ (aux_sym_178 e θ) (fun p q => f (aux_sym_5035 ((aux_sym_13 e).trans e') p q)) m m
        (fun q hq => aux_sym_4002 _ _ (aux_lem_24414 h ch lv aux_sym_9946 u cn hq)) fun p hp => b _ _ (aux_lem_877 h ch lv aux_sym_9946 u cn hp)
      choose H h1 h2 using fun i => aux_sym_3969 (ho i).1 (ho i).2
      refine ⟨∑ i, H i, .sum _ _ _ fun i _ => h1 i, fun z o => ?_⟩
      obtain ⟨p, rfl⟩ := aux_eq_lem_853 e' z
      rw [prod_eq_of_complex_lem_11, aux_eq_lem_11025 e] at *
      rw [show f _ = _ from q _ ((aux_iff_lem_1557 h _ _).1 o).1 _ ((aux_iff_lem_1557 h _ _).1 o).2, map_sum]
      simp only [← h2, prod_eq_of_complex_lem_11, Fin.prod_univ_succ]; rfl
    · rw [aux_eq_lem_11025 e, aux_eq_lem_11025 e, Fin.forall_fin_succ]
      refine .trans ⟨?_, ?_⟩ (and_congr_right fun _ => c (Fin.tail p) (Fin.tail q))
      · rintro ⟨γ, g, _, rfl, o⟩
        obtain ⟨α, s, β, t, rfl⟩ := (aux_iff_lem_81 h lv aux_sym_9946 γ).1 g
        rw [aux_eq_lem_1239, aux_iff_lem_1301] at o
        exact ⟨⟨α, s, _, rfl, o.1⟩, β, t, _, rfl, o.2⟩
      · rintro ⟨⟨α, s, _, rfl, o⟩, β, t, _, rfl, o'⟩
        exact ⟨_, (aux_iff_lem_81 h lv aux_sym_9946 _).2 ⟨α, s, β, t, rfl⟩, _, rfl, by rw [aux_eq_lem_1239, o, o']⟩
theorem aux_sym_9845 (base : auxDef_369) (aux_sym_1389 : auxDef_4396) (m0 : 0 < M) {𝒯} (B : D.Base M θ 𝒯) {e : Fin j × Fin D.n ≃ Fin E.n} (h : aux_sym_4191 e) (W) :
    aux_sym_2902.aux_sym_995 E M W ↔ aux_sym_9078.F.aux_sym_223 E.X (aux_sym_4243 (aux_sym_178 e θ)) W := by
  obtain ⟨k, aux_sym_5270, aux_sym_4002⟩ := B.full
  obtain ⟨a, b, c⟩ := aux_decl_130 ch cn lv aux_sym_9946 (fun m f => (aux_sym_4002 m f).1) j E e h
  refine ⟨fun cl => ?_, ?_⟩
  · obtain ⟨r, Θ, 𝒮, A⟩ := base E M m0 aux_sym_9946
    obtain ⟨T, hT, rfl⟩ := (aux_sym_1389 E M _ Θ 𝒮 m0 aux_sym_9946 A W).2 cl
    obtain ⟨l, -, aux_sym_9634⟩ := A.full
    have key : ∀ F ∈ T, ∃ G ∈ aux_sym_4243 (aux_sym_178 e θ), ∀ z ∈ E.X, F z = 0 ↔ G z = 0 := fun F hF => by
      obtain ⟨i, P, hP, -, rfl⟩ := hT hF
      obtain ⟨Q, q, s⟩ := b (l * i) (fun u => eval (Θ u) (P ^ k)) (by
        rw [show k * (l * i) = l * (i * k) by ring]; exact (aux_sym_9634 _ _).2 ⟨_, hP.pow _, fun _ _ => rfl⟩)
      exact ⟨_, ⟨_, Q, q, fun _ => trivial, rfl⟩, fun z o => by simp only [← s z o, map_pow, pow_eq_zero_iff aux_sym_5270.ne']⟩
    choose! G hG h_step_37178 using key
    exact ⟨G '' T, by rintro _ ⟨F, a, rfl⟩; exact hG F a, Set.ext fun z => and_congr_right fun o =>
      (forall₂_congr fun F a => h_step_37178 F a z o).trans (by simp)⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨⟨T, fun F o => ?_, rfl⟩, Set.Subset.antisymm ?_ (aux_sym_122.subset_of_subgroup_lem_4 _ _)⟩
    · obtain ⟨j, P, -, -, rfl⟩ := hT o
      exact mem_of_complex_lem_123 (s := aux_sym_178 e θ) (fun d => aux_sym_10665.P.aux_sym_9876 ((aux_sym_10665.P.aux_sym_10006 E).prod_mem (t := Finset.univ) fun i _ => a i _ (B.aux_sym_5811 (d i)))
        fun _ _ => by simp [aux_sym_178]) P
    · rintro _ ⟨γ, g, z, ⟨o, t⟩, rfl⟩
      have o' := aux_sym_122.aux_sym_7798 (((lv E M).1 γ).1 g).1 o
      refine ⟨o', fun F hF => ?_⟩
      obtain ⟨j, P, hP, -, rfl⟩ := hT hF
      obtain ⟨p, rfl⟩ := aux_eq_lem_853 e z
      obtain ⟨q, w⟩ := aux_eq_lem_853 e (aux_sym_47 γ (aux_sym_3452 e p))
      rw [w] at o' ⊢
      obtain ⟨s, -, hs⟩ := aux_sym_187 fun i => (B.sep _ ((h.2.1 p).1 o i) _ ((h.2.1 q).1 o' i)).2
        (let ⟨δ, d, _, x, y⟩ := (c p q).1 ⟨γ, g, _, rfl, w.symm⟩ i; ⟨δ, d, x ▸ y⟩)
      have := t _ hF
      simp only [prod_eq_of_complex_lem_11] at this ⊢
      rw [hs, aux_sym_4804.aux_lem_5346 hP, this, mul_zero]
theorem aux_sym_10402 (base : auxDef_369) (aux_sym_1389 : auxDef_4396) (dq : aux_sym_9078.aux_sym_6091.aux_sym_8132) (m0 : 0 < M) (C : D.AuxNs171) {e : Fin j × Fin D.n ≃ Fin E.n} (h : aux_sym_4191 e) :
    (∃ 𝒯, aux_sym_9078.F.AuxNs400 E.X (aux_sym_178 e (C.θ M)) 𝒯) ∧ aux_sym_9078.F.mvpolyComplexCoeffDef_7 (aux_sym_178 e (C.θ M)) aux_sym_9078.F.aux_sym_4014 E.X ∧
    (∀ W, aux_sym_2902.aux_sym_995 E M W ↔ aux_sym_9078.F.aux_sym_223 E.X (aux_sym_4243 (aux_sym_178 e (C.θ M))) W) ∧
    ∀ p q, aux_sym_3452 e q ∈ aux_sym_1032 (E.aux_sym_5807 M) {aux_sym_3452 e p} ↔ ∀ i, q i ∈ aux_sym_1032 (D.aux_sym_5807 M) {p i} := by
  obtain ⟨B, z⟩ := C.base M m0 aux_sym_9946
  obtain ⟨k, -, aux_sym_4002⟩ := B.full
  refine ⟨aux_decl_200 B.model (π := fun (z : aux_sym_3583 E.n ℝ) i a => z (e (i, a))) (fun z o => ?_) fun p o => ⟨_, (h.2.1 p).2 o, by simp only [aux_eq_lem_5667]⟩,
    dq _ _ _ _ aux_sym_9078.F.aux_sym_4014 ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1).to_subtype fun σ s x o => ?_, aux_sym_9845 ch cn lv aux_sym_9946 base aux_sym_1389 m0 B h,
    (aux_decl_130 ch cn lv aux_sym_9946 (fun m f => (aux_sym_4002 m f).1) j E e h).2.2⟩
  · obtain ⟨p, rfl⟩ := aux_eq_lem_853 e z
    simpa only [aux_eq_lem_5667] using (h.2.1 p).1 o
  · obtain ⟨p, rfl⟩ := aux_eq_lem_853 e x
    obtain ⟨a, b⟩ := C.ex M σ m0 aux_sym_9946 (s _ (mem_algebraicClosure_iff.2 z))
    choose q u m c using fun i => a _ ((h.2.1 p).1 o i)
    refine ⟨aux_sym_3452 e q, o, (h.2.1 q).2 fun i => (b _ _ _ (m i) (c i)).2.1, ?_⟩
    simp only [prod_eq_of_complex_lem_11, map_prod]
    exact aux_sym_187 (u := fun i l => σ (C.θ M (p i) l)) fun i => (b _ _ _ (m i) (c i)).2.2

end aux_sym_4729.U.AuxNs3972
