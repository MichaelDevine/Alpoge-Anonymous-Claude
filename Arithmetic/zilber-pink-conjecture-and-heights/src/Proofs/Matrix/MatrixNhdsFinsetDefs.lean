import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix57
import Proofs.Matrix.MatrixSubmoduleLinearMapDefs6

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_5183.T
open Matrix Finset aux_sym_6671.LT.R
attribute [-simp] zsmul_eq_mul
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {𝓜 : Set (aux_sym_8101 r)} {u v μ b : aux_sym_8101 r} {I : Finset (Fin r)} {j : Fin r}

structure AuxStruct50 (A : Matrix (Fin r) (Fin r) ℤ) : Prop where
  sym : Aᵀ = A
  two : ∀ i, A i i = 2
  neg : ∀ i j, i ≠ j → A i j ≤ 0
  pos : ∀ v : aux_sym_8101 r, v ≠ 0 → 0 < v ⬝ᵥ A *ᵥ v
  con : auxDef_157 A univ
abbrev AuxNs133 (A : Matrix (Fin r) (Fin r) ℤ) (μ : aux_sym_8101 r) : Prop := ∀ v, aux_sym_9152 A univ v → |v ⬝ᵥ μ| ≤ 1
abbrev aux_sym_995 (A : Matrix (Fin r) (Fin r) ℤ) (μ μ' : aux_sym_8101 r) : Prop := ∃ v, μ - μ' = A *ᵥ v
def aux_sym_5197 (A : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (aux_sym_8101 r)) : Prop := ∃ (e : Fin r ≃ Fin r) (f : aux_sym_8101 r → aux_sym_8101 r),
  (∀ μ ∈ 𝓜, aux_sym_995 (A.submatrix e e) (μ ∘ e) (f μ)) ∧ aux_sym_2427 (A.submatrix e e) (f '' 𝓜)
theorem aux_sym_8565 (F : Set (aux_sym_8101 r)) (c : ∀ μ ∈ 𝓜, ∃ y ∈ F, aux_sym_995 A μ y) (t : ∀ 𝓝 ⊆ F, (∀ μ ∈ 𝓜, ∃ y ∈ 𝓝, aux_sym_995 A μ y) → aux_sym_2427 A 𝓝) : aux_sym_5197 A 𝓜 := by
  choose! f a c using c
  exact ⟨.refl _, f, c, t _ (Set.image_subset_iff.2 a) fun μ m => ⟨_, ⟨μ, m, rfl⟩, c μ m⟩⟩
theorem aux_lem_7143 (e : Fin r ≃ Fin r) (h : aux_sym_5197 (A.submatrix e e) ((· ∘ e) '' 𝓜)) : aux_sym_5197 A 𝓜 :=
  let ⟨e', f, a, t⟩ := h; ⟨e'.trans e, fun μ => f (μ ∘ e), fun μ m => a _ ⟨μ, m, rfl⟩, Set.image_image f (· ∘ e) 𝓜 ▸ t⟩
theorem aux_lem_6544 (h : v ⬝ᵥ A *ᵥ v = 2) : aux_sym_9152 A univ v := ⟨h, fun i n => (n (mem_univ i)).elim⟩
theorem aux_eq_lem_5568 (e : Fin r ≃ Fin r) (v : aux_sym_8101 r) : v ⬝ᵥ A.submatrix e e *ᵥ v = (v ∘ e.symm) ⬝ᵥ A *ᵥ (v ∘ e.symm) := by
  rw [submatrix_mulVec_equiv, comp_equiv_symm_dotProduct]
theorem AuxNs133.aux_sym_152 (h : AuxNs133 A μ) (e : Fin r ≃ Fin r) : AuxNs133 (A.submatrix e e) (μ ∘ e) := fun v a =>
  comp_equiv_symm_dotProduct v μ e ▸ h _ (aux_lem_6544 (aux_eq_lem_5568 e v ▸ a.1))
theorem aux_eq_lem_5020 (m : j ∈ I) (h : ∀ i ∉ I, v i = 0) : aux_sym_9748 (I.erase j) v = v j :=
  sum_eq_single_of_mem j (by simp) fun i a d => h i (by simpa [d] using a)
theorem aux_decl_49 {n : ℕ} {g : Fin n → Fin r} (h : A.submatrix g g = CartanMatrix.A n) (l : 2 ≤ n) : auxDef_157 A (univ.image g) := by
  have e : ∀ a b, A (g a) (g b) = CartanMatrix.A n a b := congrFun₂ h
  have i : Function.Injective g := fun a b q => by_contra fun d => by
    have := (e a a).symm.trans ((congrArg (A (g a)) q).trans (e a b))
    simp only [CartanMatrix.A, of_apply, d, if_true, if_false] at this
    split_ifs at this <;> omega
  refine ⟨by rwa [card_image_of_injective _ i, card_fin], fun S s ⟨x, m⟩ c => s.antisymm (image_subset_iff.2 fun k _ => ?_)⟩
  obtain ⟨a, -, rfl⟩ := mem_image.1 (s m)
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have : ∀ k, g k ∈ S ↔ g 0 ∈ S := fun k => by
    induction k using Fin.induction with
    | zero => rfl
    | succ k q => exact Iff.trans ⟨fun p => c _ p _ (by simp) (by simp [e, CartanMatrix.A, Fin.ext_iff]),
        fun p => c _ p _ (by simp) (by simp [e, CartanMatrix.A, Fin.ext_iff])⟩ q
  exact (this k).2 ((this a).1 m)
namespace AuxStruct50
variable (h : AuxStruct50 A)
include h
theorem aux_sym_152 (e : Fin r ≃ Fin r) : AuxStruct50 (A.submatrix e e) := ⟨congrArg (submatrix · e e) h.sym, fun _ => h.two _,
  fun _ _ d => h.neg _ _ (e.injective.ne d), fun v z => aux_eq_lem_5568 e v ▸ h.pos _ fun q => z (funext fun i => by simpa using congrFun q (e i)),
  h.con.1, fun S _ n c => eq_univ_of_forall fun i => by
    simpa using (h.con.2 (S.map e.toEmbedding) (subset_univ _) n.map fun a m b _ z => by
      simpa using c (e.symm a) (by simpa using m) (e.symm b) (mem_univ _) (by simpa using z)).ge (mem_univ (e i))⟩
theorem aux_sym_7769 (u v : aux_sym_8101 r) : u ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ u := by rw [dotProduct_mulVec, ← mulVec_transpose, h.sym, dotProduct_comm]
theorem aux_sym_273 (a c : ℤ) (u v : aux_sym_8101 r) : (a • u - c • v) ⬝ᵥ A *ᵥ (a • u - c • v) =
    a * a * u ⬝ᵥ A *ᵥ u - 2 * a * c * u ⬝ᵥ A *ᵥ v + c * c * v ⬝ᵥ A *ᵥ v := by
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, h.aux_sym_7769 v u]; ring
theorem aux_sym_6 (v : aux_sym_8101 r) : 0 ≤ v ⬝ᵥ A *ᵥ v := (eq_or_ne v 0).elim (fun z => by simp [z]) fun z => (h.pos v z).le
theorem aux_sym_3 {t : ℤ} (p : 0 < t) (a : A *ᵥ v = t • μ) (l : v ⬝ᵥ μ < 2 * t) : AuxNs133 A μ := fun u c => by
  have := h.aux_sym_6 ((t * u ⬝ᵥ μ) • u - (2 : ℤ) • v)
  rw [h.aux_sym_273, c.1, a, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  have : u ⬝ᵥ μ * u ⬝ᵥ μ < 4 := by
    by_contra
    nlinarith [mul_pos p p]
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
theorem aux_sym_7151 (a : v ⬝ᵥ A *ᵥ v = 2) (c : b ⬝ᵥ A *ᵥ b = 2) (n : v ⬝ᵥ μ ≠ 0) (z : b ⬝ᵥ μ = 0) : |v ⬝ᵥ A *ᵥ b| ≤ 1 := by
  have q := fun s : ℤ => (h.pos _ fun o => n (by simpa [z] using congrArg (· ⬝ᵥ μ) o)).trans_eq (h.aux_sym_273 1 s v b)
  have := q 1; have := q (-1)
  rw [abs_le]; omega
theorem aux_decl_213 (a : ∀ i ∉ I, v i = 0) (c : ∀ i ∈ I, (A *ᵥ v) i = 0) : v = 0 := by_contra fun n => (h.pos v n).ne'
  (sum_eq_zero fun i _ => mul_eq_zero.2 ((em (i ∈ I)).symm.imp (a i) (c i)))
theorem aux_decl_765 {W : aux_sym_8101 r → aux_sym_8101 r → Prop} (a : ∀ x, W x x) (l : ∀ x y i, W (x - A *ᵥ Pi.single i (x i)) y → W x y)
    (c : ∀ x y i, W x (y - A *ᵥ Pi.single i (y i)) → W x y) {x y : aux_sym_8101 r} (p : AuxNs133 A x) (q : AuxNs133 A y) (e : aux_sym_995 A x y) : W x y := by
  obtain ⟨v, e⟩ := e
  have o : ∀ i, (Pi.single i 1 : aux_sym_8101 r) ⬝ᵥ A *ᵥ Pi.single i 1 = 2 := fun i => by simp [h.two]
  have aux_sym_8801 : ∀ x i, AuxNs133 A x → AuxNs133 A (x - A *ᵥ Pi.single i (x i)) := fun x i p u m => by
    convert p _ (aux_lem_6544 ((h.aux_sym_273 1 (u ⬝ᵥ A *ᵥ Pi.single i 1) u (Pi.single i 1)).trans (by rw [m.1, o]; ring))) using 2
    simp [h.aux_sym_7769 u, -mulVec_single, mul_comm]
  induction n : ∑ i, (v i).natAbs using Nat.strong_induction_on generalizing x y v with | _ n ih =>
  rcases eq_or_ne v 0 with rfl | z
  · exact sub_eq_zero.1 (e.trans (mulVec_zero _)) ▸ a x
  obtain ⟨i, -, k⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => 0) (g := fun i => v i * (x i - y i))
    (sum_const_zero.trans_lt (e ▸ h.pos v z :))
  have sh : ∀ t, (v i - t).natAbs < (v i).natAbs → ∑ k, ((v - Pi.single i t : aux_sym_8101 r) k).natAbs < ∑ k, (v k).natAbs := fun t l =>
    sum_lt_sum (fun k _ => by
      rcases eq_or_ne k i with rfl | d
      · simpa using l.le
      simp [d]) ⟨i, mem_univ _, by simpa using l⟩
  rw [n] at sh
  have p' := p _ (aux_lem_6544 (o i))
  have q' := q _ (aux_lem_6544 (o i))
  simp only [single_dotProduct, one_mul, abs_le, mul_pos_iff] at p' q' k
  by_cases s : (v i - x i).natAbs < (v i).natAbs
  · exact l _ _ i (ih _ (sh _ s) (aux_sym_8801 x i p) q _ (by rw [mulVec_sub, ← e]; abel) rfl)
  exact c _ _ i (ih _ (sh (-y i) (by omega)) p (aux_sym_8801 y i q) _ (by rw [mulVec_sub, ← e, Pi.single_neg, mulVec_neg]; abel) rfl)
theorem nz (p : AuxNs133 A μ) (e : aux_sym_995 A μ 0) : μ = 0 := by
  have : ∀ x i, x - A *ᵥ Pi.single i (x i) = 0 ↔ x = 0 := fun x i => ⟨fun z => by
    have : x i = 0 := by have := congrFun z i; simp [h.two] at this; omega
    simpa [this] using z, fun z => by simp [z]⟩
  exact (h.aux_decl_765 (W := fun x y => x = 0 ↔ y = 0) (fun _ => .rfl) (fun x _ i => (this x i).symm.trans) (fun _ y i a => a.trans (this y i))
    p (fun _ _ => by simp) e).2 rfl
theorem triv (c : auxDef_157 A I) (n : ∃ μ ∈ 𝓜, ∃ j ∈ I, μ j ≠ 0) : aux_sym_9729 A 𝓜 I (fun _ => I) ∅ :=
  ⟨fun _ => ⟨subset_rfl, c⟩, by simp, fun _ _ _ _ a _ _ => a, fun v _ _ a _ _ => ⟨0, by
    rw [aux_sym_9748, sum_eq_zero fun i m => a.2 i (mem_compl.1 m)]; exact .zero⟩, fun _ => n.imp fun μ m => ⟨m.1, m.2, fun u u' a a' q => by
    rw [sub_eq_zero.1 (h.aux_decl_213 (v := u - u') (I := I) (fun i k => by simp [a.elim (congrFun · i) (·.2 i k), a'.elim (congrFun · i) (·.2 i k)])
      fun i k => by simp [mulVec_sub, q i k])]⟩⟩
theorem aux_lem_5152 {t : ℤ} (a : ∀ i ∉ I, b i = 0) (c : ∀ i ∈ I, (A *ᵥ b) i = (Pi.single j t : aux_sym_8101 r) i) {u' : aux_sym_8101 r} (p : ∀ i ∉ I, u i = 0)
    (p' : ∀ i ∉ I, u' i = 0) (q : ∀ i ∈ I.erase j, (A *ᵥ u) i = (A *ᵥ u') i) : ∃ s : ℤ, t • (u - u') = s • b :=
  ⟨(A *ᵥ (u - u')) j, sub_eq_zero.1 (h.aux_decl_213 (I := I) (fun i k => by
    simp [a i k, p i k, p' i k]) fun i k => by
    rcases eq_or_ne i j with rfl | d
    · simp [mulVec_sub, mulVec_smul, c i k, mul_comm]
    simp [mulVec_sub, mulVec_smul, c i k, d, q i (mem_erase.2 ⟨d, k⟩)])⟩
end AuxStruct50
instance : Decidable (auxDef_157 A I) := (fun a : Fin r → Fin r → ℤ =>
  (inferInstance : Decidable (2 ≤ #I ∧ ∀ S ⊆ I, S.Nonempty → (∀ i ∈ S, ∀ j ∈ I, a i j ≠ 0 → j ∈ S) → S = I))) A
def AuxNs3155 (a : Fin r → Fin r → ℤ) (col : Finset (Fin r)) : Prop := ∀ i j, i ≠ j → a i j ≠ 0 → (i ∈ col ↔ j ∉ col)
instance : Decidable (AuxNs3155 A I) := (fun a : Fin r → Fin r → ℤ => (by unfold AuxNs3155; infer_instance : Decidable (AuxNs3155 a I))) A
def aux_sym_2591 (A : Matrix (Fin r) (Fin r) ℤ) (μ : aux_sym_8101 r) (I : Finset (Fin r)) (j : Fin r) (β : Finset (aux_sym_8101 r)) (θ : aux_sym_8101 r) : Prop :=
  j ∈ I ∧ (∃ i ∈ I.erase j, μ i ≠ 0) ∧ auxDef_157 A (I.erase j) ∧
    (∀ b ∈ β, aux_sym_9152 A I b ∧ b ⬝ᵥ μ = 0 ∧ Odd (b j) ∧ ∀ b' ∈ β, b ≠ b' → b ⬝ᵥ A *ᵥ b' = 0) ∧
    (∀ i ∈ I, (A *ᵥ ∑ b ∈ β, b) i = (Pi.single j 2 : aux_sym_8101 r) i) ∧ (#β ≤ 3 ∨ θ ⬝ᵥ A *ᵥ θ = 2 ∧ ∑ b ∈ β, b = (2 : ℤ) • θ)
theorem AuxStruct50.aux_lem_276 (h : AuxStruct50 A) {β : Finset (aux_sym_8101 r)} {θ : aux_sym_8101 r} (p : aux_sym_2591 A μ I j β θ) (m : 𝓜 ⊆ {0, μ, -μ}) (n : ∃ x ∈ 𝓜, x ≠ 0) :
    aux_sym_9729 A 𝓜 I (fun _ => I.erase j) β := by
  obtain ⟨p1, ⟨o, aux_sym_9003, aux_sym_6212⟩, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := p
  have z : ∀ v, v ⬝ᵥ μ = 0 → ∀ x ∈ 𝓜, v ⬝ᵥ x = 0 := fun v a x k => by rcases m k with rfl | rfl | rfl <;> simp [a]
  have s0 : (∑ b ∈ β, b) ⬝ᵥ μ = 0 := by rw [sum_dotProduct, sum_eq_zero fun b a => (aux_sym_838 b a).2.1]
  have s : ∀ v, aux_sym_9152 A I v → v ⬝ᵥ A *ᵥ ∑ b ∈ β, b = v j * 2 := fun v a => (sum_congr rfl fun i _ => (em (i ∈ I)).elim
    (fun k => by rw [aux_sym_2364 i k]) fun k => by simp [a.2 i k]).trans (dotProduct_single v 2 j)
  refine ⟨fun _ => ⟨erase_subset _ _, p2⟩, fun b a => ⟨(aux_sym_838 b a).1, z b (aux_sym_838 b a).2.1, fun _ => aux_eq_lem_5020 p1 (aux_sym_838 b a).1.2 ▸ (aux_sym_838 b a).2.2.1,
    (aux_sym_838 b a).2.2.2⟩, fun _ v x k a d e => ⟨a.1, fun i q => (eq_or_ne i j).elim (fun q => ?_) fun d => a.2 i fun k => q (mem_erase.2 ⟨d, k⟩)⟩,
    fun v x _ a _ e => ⟨0, ?_⟩, fun _ => n.imp fun x k => ⟨k.1, ⟨o, aux_sym_9003, ?_⟩, fun u u' a a' q => ?_⟩⟩
  · have d := mt (z v · x k) d
    have := s v a
    rw [aux_eq_lem_5020 p1 a.2, Int.even_iff] at e
    subst q
    rcases aux_sym_7726 with l | ⟨l, l'⟩
    · have q := (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul β _ 1 fun b k => h.aux_sym_7151 a.1 (aux_sym_838 b k).1.1 d (aux_sym_838 b k).2.1)
      rw [← dotProduct_sum, ← mulVec_sum, this, nsmul_eq_mul, abs_le] at q
      omega
    have q := abs_le.1 (h.aux_sym_7151 a.1 l d (by simpa [l'] using s0))
    rw [l', mulVec_smul, dotProduct_smul, smul_eq_mul] at this
    omega
  · have := s v a
    rw [mulVec_sum, dotProduct_sum, sum_eq_zero e] at this
    exact aux_eq_lem_5020 p1 a.2 ▸ ⟨0, by omega⟩
  · rcases m k.1 with rfl | rfl | rfl
    exacts [(k.2 rfl).elim, aux_sym_6212, neg_ne_zero.2 aux_sym_6212]
  obtain ⟨c, q⟩ := h.aux_lem_5152 (fun i k => (Finset.sum_apply _ _ _).trans (sum_eq_zero fun b a => (aux_sym_838 b a).1.2 i k)) aux_sym_2364
    (fun i k => a.elim (congrFun · i) (·.2 i k)) (fun i k => a'.elim (congrFun · i) (·.2 i k)) q
  simpa [z _ s0 x k.1, sub_eq_zero] using congrArg (· ⬝ᵥ x) q
def AuxNs1526 (A : Matrix (Fin r) (Fin r) ℤ) (μ ϖ : aux_sym_8101 r) (s : Finset (aux_sym_8101 r)) (col I : Finset (Fin r)) (β : Finset (aux_sym_8101 r)) {n : ℕ}
    (g : Fin (n + 2) → Fin r) (k : ℤ) : Prop :=
  (0 ∈ s ∧ ϖ ≠ 0) ∧ (∀ m ∈ s, ∀ i, m + Pi.single i (wt A ϖ m i) ∈ s) ∧ (∀ m ∈ s, ∀ i, |wt A ϖ m i| ≤ 1) ∧
  (∀ m ∈ s, m ≠ 0 → ∃ i, wt A ϖ m i = -1) ∧ AuxNs3155 A col ∧
  (∀ m ∈ s, Even (aux_sym_9748 I m + 0) → m ⬝ᵥ μ = k ∨ m ⬝ᵥ μ = k + 1) ∧ 0 < #{m ∈ s | Even (aux_sym_9748 I m + 0) ∧ wt A ϖ m (g 0) = 1} ∧
  (2 * #{m ∈ s | Even (aux_sym_9748 I m + 0)} ≠ #s ∨ ∀ m ∈ s, ∃ b ∈ β, b ⬝ᵥ wt A ϖ m ≠ 0) ∧
  (A.submatrix g g = CartanMatrix.A (n + 2) ∧ ∀ i, g i ∈ I) ∧ Std A ϖ g 0 0 ∧
  (∀ m ∈ s, ∀ m' ∈ s, ¬ Even (aux_sym_9748 I m + aux_sym_9748 I m') → ∃ j ∈ I, wt A ϖ m j ≠ wt A ϖ m' j) ∧
  ∀ m ∈ s, Even (aux_sym_9748 I m + 0) → Std A ϖ g 0 m → m ⬝ᵥ μ = 0
theorem AuxStruct50.aux_sym_1205 (h : AuxStruct50 A) {ϖ θ : aux_sym_8101 r} {s β β' : Finset (aux_sym_8101 r)} {col : Finset (Fin r)} {n : ℕ} {g : Fin (n + 2) → Fin r} {k : ℤ}
    (f : AuxNs1526 A μ ϖ s col (univ.erase j) β g k) (p : aux_sym_2591 A μ univ j β θ) (q : AuxNs133 A μ) (m : 𝓜 ⊆ {0, μ, -μ}) (z : ∃ x ∈ 𝓜, x ≠ 0)
    (c : aux_sym_9729 A 𝓜 (univ.erase j) (fun _ => univ.image g) β') : aux_sym_2427 A 𝓜 := by
  obtain ⟨f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362, aux_sym_6272, aux_sym_1203, aux_sym_8625, g1, g2, aux_sym_8244⟩ := f
  refine ⟨ϖ, s, col, _, β, fun _ => 0, ⟨h.sym, h.two, h.neg, h.pos, h.con, f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991⟩, h.aux_lem_276 p m z, fun x a => ?_, rfl,
    ⟨g 0, _, aux_sym_6272, fun _ => ⟨aux_sym_8625.2 0, rfl⟩⟩, aux_sym_1203.imp (⟨rfl, rfl, ·⟩) fun a m b _ _ d _ => let ⟨b, u, v⟩ := a m b; (v (d b u).1).elim,
    fun _ => ⟨_, g, β', c, ⟨aux_sym_8625.1, Nat.le_add_left 2 n, aux_sym_8625.2⟩, ⟨0, f1.1, by simp [aux_sym_9748], g1⟩, fun m a m' b d => by_contra fun n =>
      let ⟨j, u, v⟩ := g2 m a m' b n; v (d j u), fun x a u b u' b' e e' d d' => ?_⟩⟩
  · rcases m a with rfl | rfl | rfl
    exacts [⟨fun _ _ => by simp, 0, fun _ _ _ _ => by simp⟩, ⟨q, k, fun _ => aux_sym_2362⟩, ⟨fun v a => by simpa using q v a, -k - 1,
      fun _ m a b => by have := aux_sym_2362 m a b; rw [dotProduct_neg]; omega⟩]
  rcases m a with rfl | rfl | rfl <;> simp [aux_sym_8244 u b e d, aux_sym_8244 u' b' e' d']
theorem aux_sym_205 {t : ℤ} (p : t = 2 ∨ t = 3) (a : A *ᵥ v = t • μ) {V : Matrix (Fin r) (Fin r) ℤ} (c : A * V + vecMulVec μ b = 1) (x : aux_sym_8101 r) :
    ∃ y ∈ ({0, μ, -μ} : Set (aux_sym_8101 r)), aux_sym_995 A x y := by
  obtain ⟨q, s, e, l⟩ : ∃ q s, b ⬝ᵥ x = q * t + s ∧ (s = 0 ∨ s = 1 ∨ s = -1) :=
    ⟨(b ⬝ᵥ x + 1) / t, (b ⬝ᵥ x + 1) % t - 1, by rcases p with rfl | rfl <;> omega⟩
  refine ⟨s • μ, by rcases l with rfl | rfl | rfl <;> simp, V *ᵥ x + q • v, ?_⟩
  nth_rw 1 [← one_mulVec x, ← c]
  rw [add_mulVec, vecMulVec_mulVec, mulVec_add, mulVec_smul, a, mulVec_mulVec, e, op_smul_eq_smul]
  module
theorem AuxStruct50.aux_sym_82 (h : AuxStruct50 A) (m : ∀ μ ∈ 𝓜, AuxNs133 A μ) (z : ∃ x ∈ 𝓜, x ≠ 0) {𝓝 : Set (aux_sym_8101 r)} (c : ∀ μ ∈ 𝓜, ∃ y ∈ 𝓝, aux_sym_995 A μ y) :
    ∃ x ∈ 𝓝, x ≠ 0 := let ⟨x, a, d⟩ := z; let ⟨y, b, e⟩ := c x a; ⟨y, b, fun o => d (h.nz (m x a) (o ▸ e))⟩
theorem aux_ne_zero_lem_955 (m : 𝓜 ⊆ {0, μ, -μ}) (z : ∃ x ∈ 𝓜, x ≠ 0) (a : j ∈ I ∧ μ j ≠ 0) : ∃ μ ∈ 𝓜, ∃ j ∈ I, μ j ≠ 0 :=
  z.imp fun x k => ⟨k.1, j, a.1, by rcases m k.1 with rfl | rfl | rfl; exacts [(k.2 rfl).elim, a.2, neg_ne_zero.2 a.2]⟩

end aux_sym_6671.aux_sym_5183.T
