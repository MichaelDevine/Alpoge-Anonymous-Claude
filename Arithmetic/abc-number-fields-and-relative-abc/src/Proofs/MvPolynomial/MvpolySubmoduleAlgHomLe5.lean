import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem12

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs793
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10058
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

private theorem aux_le_lem_8312 {n N t T c aux_sym_5053 : ℕ} (hT : 2 ≤ T) (h_step_11398 : aux_sym_5053 ≤ T)
    (hc : (t + 1) * (4 * (n + 1) * (n * N + 1) * T + n * N + N + 1) ≤ c) :
    2 * ((n * N + 1) * aux_sym_5053 + 1) ≤ c ∧ n * aux_sym_5053 * N ≤ (n * N + 1) * aux_sym_5053 + 1 ∧
    2 * ((n * N + 1) * aux_sym_5053 + 1) + n * N * (2 * ((n * N + 1) * aux_sym_5053 + 1)) + (n * N + 1) * T ≤
        2 * c ^ 2 ∧
    (n * N + 1) * T + (n * aux_sym_5053 + n * (2 * ((n * N + 1) * aux_sym_5053 + 1) - 1)) * N ≤ 2 * c ^ 2 ∧
    n * (2 * ((n * N + 1) * aux_sym_5053 + 1)) + n * aux_sym_5053 ≤ c ∧ (n * N + 1) * T ≤ c ∧
        (n * N + 1) * T * t ≤ c := by
  have e1 : n * aux_sym_5053 * N = n * N * aux_sym_5053 := by ring
  have e2 : (n * aux_sym_5053 + n * (2 * ((n * N + 1) * aux_sym_5053 + 1) - 1)) * N ≤
      n * N * (aux_sym_5053 + 2 * ((n * N + 1) * aux_sym_5053 + 1)) := by
    generalize 2 * ((n * N + 1) * aux_sym_5053 + 1) = x
    have h1 : n * (x - 1) ≤ n * x := Nat.mul_le_mul_left n (Nat.sub_le x 1)
    calc (n * aux_sym_5053 + n * (x - 1)) * N ≤ (n * aux_sym_5053 + n * x) * N := Nat.mul_le_mul_right _ (by omega)
      _ = n * N * (aux_sym_5053 + x) := by ring
  have aux_sym_7858 : 4 * (n + 1) * (n * N + 1) * T =
      n * (4 * ((n * N + 1) * T)) + 4 * ((n * N + 1) * T) := by ring
  rw [e1]
  rw [aux_sym_7858] at hc
  refine (fun h => ?_) e2
  clear e2
  generalize n * N = u at hc h ⊢
  have hB : u * aux_sym_5053 + aux_sym_5053 = (u + 1) * aux_sym_5053 := by ring
  have hb : (u + 1) * aux_sym_5053 ≤ (u + 1) * T := Nat.mul_le_mul_left _ h_step_11398
  have hX : T ≤ (u + 1) * T := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hu : u + 1 ≤ (u + 1) * T := Nat.le_mul_of_pos_right _ (by omega)
  have hX2 : 2 * (u + 1) ≤ (u + 1) * T := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hT
  have h_step_44954 : n * (4 * ((u + 1) * T)) + 4 * ((u + 1) * T) + u + N + 1 ≤ c :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hc
  have hc1 : u + 1 ≤ c := by omega
  have aux_sym_514 : 2 * ((u + 1) * aux_sym_5053 + 1) + T ≤ c := by omega
  have hcc : c * c ≤ 2 * c ^ 2 := by rw [sq]; omega
  refine ⟨by omega, by omega, ?_, ?_, ?_, by omega, ?_⟩
  · have : 2 * ((u + 1) * aux_sym_5053 + 1) + u * (2 * ((u + 1) * aux_sym_5053 + 1)) + (u + 1) * T =
        (u + 1) * (2 * ((u + 1) * aux_sym_5053 + 1) + T) := by ring
    rw [this]
    exact (Nat.mul_le_mul hc1 aux_sym_514).trans hcc
  · have h3 : aux_sym_5053 + 2 * ((u + 1) * aux_sym_5053 + 1) ≤ c := by omega
    have h4 := Nat.mul_le_mul_left u h3
    have h5 : u * c + c = (u + 1) * c := by ring
    have aux_sym_10106 := Nat.mul_le_mul_right c hc1
    omega
  · have h3 : 2 * ((u + 1) * aux_sym_5053 + 1) + aux_sym_5053 ≤ 4 * ((u + 1) * T) := by omega
    have h4 := Nat.mul_le_mul_left n h3
    have h5 : n * (2 * ((u + 1) * aux_sym_5053 + 1)) + n * aux_sym_5053 = n * (2 * ((u + 1) * aux_sym_5053 + 1) + aux_sym_5053) := by ring
    omega
  · have h3 : (u + 1) * T * t ≤ (t + 1) *
        (n * (4 * ((u + 1) * T)) + 4 * ((u + 1) * T) + u + N + 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
    omega

namespace AuxStruct29
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : AuxStruct29 p α β κ)

open aux_sym_5167.V.aux_sym_309.AuxNs3557 aux_sym_5167.aux_sym_10678.AuxNs2143

private def aux_decl_173 (j : ℕ) : Submodule (aux_sym_7932 p) D.Field where
  carrier := {y | ∃ Q : AuxNs536 (aux_sym_7932 p) D.n α, algebraMap _ D.Field Q =
      algebraMap _ D.Field D.coeffDef_34 ^ D.auxDef_9520 * y ∧
    D.aux_sym_8958 Q ∈ (D.aux_sym_8607 j ⊔ D.submoduleDef_32) * submoduleDef_45 p _ (aux_sym_7932 p) 1 (D.c ^ 2 : ℕ)}
  add_mem' := by
    rintro y y' ⟨Q, hQ, hl⟩ ⟨Q', hQ', hl'⟩
    exact ⟨Q + Q', by rw [map_add, hQ, hQ', mul_add], by rw [map_add]; exact add_mem hl hl'⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := by
    rintro r y ⟨Q, hQ, hl⟩
    refine ⟨r • Q, ?_, by rw [map_smul]; exact Submodule.smul_mem _ r hl⟩
    simp only [Algebra.smul_def, map_mul, hQ, ← IsScalarTower.algebraMap_apply]
    ring

private theorem aux_le_lem_9928 (j : ℕ) : D.aux_sym_8607 j ≤ D.aux_sym_8607 (j + 1) := by
  simp only [aux_sym_8607, wittMvpolySubmoduleDef_24, aux_sym_5167.null]
  exact le_sup_left

private theorem aux_le_lem_9067 (a : ℕ) : D.aux_sym_8607 (3 * a) ≤ D.aux_sym_8607 (3 * (a + 1)) := by
  rw [show 3 * (a + 1) = 3 * a + 1 + 1 + 1 by ring]
  exact (D.aux_le_lem_9928 _).trans ((D.aux_le_lem_9928 _).trans (D.aux_le_lem_9928 _))

private theorem aux_le_lem_272 {b : ℝ} (m : ℕ) : D.aux_decl_369 b ^ m ≤ D.aux_decl_369 (m * b) := by
  induction m with
  | zero => simpa using Submodule.one_le.2 D.aux_mem_lem_2571
  | succ m ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ((D.aux_le_lem_8420 _ _).trans (D.aux_le_lem_24 ?_))
    push_cast
    linarith

private theorem le_of_submodule_lem_54 (𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field) (h𝒞 : D.submodule_aux_3 𝒞) {a : ℕ}
    (ha : a ≤ D.len) :
    𝒞 a ⊔ D.aux_decl_31 ≤ D.aux_decl_369 ((D.N + 1) * D.k : ℕ) := by
  refine sup_le ?_ (D.aux_le_lem_990.trans (D.aux_le_lem_24 (Nat.cast_le.2 (by nlinarith))))
  cases a with
  | zero => rw [h𝒞.1]; exact bot_le
  | succ a => exact (h𝒞.2.1 a (by omega)).1.trans (D.aux_le_lem_24 (Nat.cast_le.2 (by nlinarith)))

private theorem aux_le_lem_10655 : (D.N + 1) * D.k + D.k ≤ D.aux_decl_97 := by
  unfold aux_decl_97
  nlinarith

private theorem le_of_submodule_lem_4 (𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field) (h𝒞 : D.submodule_aux_3 𝒞) {a : ℕ}
    (ha : a ≤ D.len) : (𝒞 a ⊔ D.aux_decl_31) * D.aux_decl_369 D.k ≤ D.aux_decl_369 D.aux_decl_97 :=
  (mul_le_mul' (D.le_of_submodule_lem_54 𝒞 h𝒞 ha) le_rfl).trans ((D.aux_le_lem_8420 _ _).trans
    (D.aux_le_lem_24 (by exact_mod_cast D.aux_le_lem_10655)))

private theorem aux_eq_lem_7603 {y : D.Field} (hy : y ∈ D.aux_decl_369 D.auxDef_2926) :
    ∃ Q ∈ submoduleDef_45 p (fun _ : α => D.n) (aux_sym_7932 p) 1 ((D.n * D.N + 1) * D.auxDef_2926 : ℕ),
      algebraMap _ D.Field Q = algebraMap _ D.Field D.coeffDef_34 ^ D.auxDef_9520 * y :=
  D.aux_lem_4706 hy

private theorem aux_lem_13075 (𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field) (h𝒞 : D.submodule_aux_3 𝒞) {a : ℕ}
    (ha : a < D.len)
    {q : D.Field} (hq : q ∈ 𝒞 (a + 1) ⊔ D.aux_decl_31) :
    ∃ (P R : AuxNs536 (aux_sym_7932 p) D.n (α ⊕ β)) (o v : D.Field),
      (P ∈ submoduleDef_45 p _ (aux_sym_7932 p) (D.τ ∘ .inl) (D.γ a) ∧ P ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 D.k ∧
          R ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 D.k ∧
        D.algHomDef_22 (P - coeffDef_24 p (aux_sym_7932 p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.aux_decl_31) * D.aux_decl_369 D.k) ∧
      o ∈ D.aux_decl_369 D.k ∧ v ∈ (𝒞 a ⊔ D.aux_decl_31) * D.aux_decl_369 D.k ∧ q = D.algHomDef_22 P * o + v := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
  obtain ⟨P, R, h1, h2, h3, h4, h5⟩ := (h𝒞.2.1 a ha).2 y hy
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 h4
  obtain ⟨o, ho, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy₁
  refine ⟨P, R, o, y₂ + z, ⟨h1, h2, h3, h5⟩, ho, add_mem hy₂ ?_, by ring⟩
  simpa using Submodule.mul_mem_mul (Submodule.mem_sup_right hz)
    (D.aux_le_lem_24 (Nat.cast_nonneg D.k) D.aux_mem_lem_2571)

private theorem aux_lem_19202 (F : AuxNs536 (aux_sym_7932 p) D.n α) : D.algHomDef_34 (pull p (aux_sym_7932 p) D.n .inl F) =
    D.aux_sym_8958 F := by
  have h1 : pull p (aux_sym_7932 p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (aux_sym_7932 p) _ (fun s => aux_sym_3790 p (fun _ : α ⊕ β => D.n) (aux_sym_7932 p) (Sum.inl s)) F := rfl
  rw [algHomDef_34, aux_sym_8958, h1, aux_sym_5167.aux_sym_10678.AuxNs2322.aux_lem_3436]
  simp only [aux_sym_5167.V.aux_sym_309.AuxNs3557.witt_lem_44]
  rfl

private theorem aux_mem_lem_2658 : D.aux_sym_8958 D.coeffDef_34 ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 D.N := by
  have : CharP (aux_sym_7932 p) p := inferInstance
  rw [← D.aux_lem_19202, D.aux_eq_lem_16152]
  exact (D.aux_sym_6574 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 _ _
    (by rw [Pi.one_comp]; exact aux_sym_5167.V.aux_sym_309.AuxNs2723.mem_of_witt_mvpoly_lem_11
          (β := β) D.aux_sym_974 D.mvpoly_fld_7)

private theorem aux_mem_lem_1239 {ω : (α ⊕ β) ⊕ Bool → ℝ} {b : ℝ} {Q : AuxNs536 (aux_sym_7932 p) D.n α}
    (hQ : Q ∈ submoduleDef_45 p _ (aux_sym_7932 p) (ω ∘ fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool)) b) :
    D.aux_sym_8958 Q ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω b :=
  (D.aux_sym_6574 (fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool))
    (Sum.inl_injective.comp Sum.inl_injective)).1 ω b Q hQ

private theorem aux_mem_lem_955 {ι : Type} {ω : ι → ℝ} {t b : ℝ} (ht : 0 ≤ t) (hω : ∀ l, ω l ≤ t)
    {Q : AuxNs536 (aux_sym_7932 p) D.n ι} (h : Q ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 b) : Q ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω (b * t) := by
  refine aux_sym_6919.2 fun m hm => (aux_lem_31732 (ω' := fun _ => t) hω m).trans ?_
  have e : aux_sym_377 p (fun _ : ι => t) m = aux_sym_377 p 1 m * t := by
    simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Pi.one_apply, one_mul,
        nsmul_eq_mul]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (aux_sym_6919.1 h m hm) ht

private theorem prod_mem_lem_31 {ι : Type} (s : Finset ι) (f : ι → AuxNs536 (aux_sym_7932 p) D.n (α ⊕ β)) {b : ℝ}
    (h : ∀ i ∈ s, f i ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 b) : ∏ i ∈ s, f i ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (s.card * b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_mem_lem_2416 (p := p) (K := aux_sym_7932 p) (ω := 1)
               (dep := fun _ : α ⊕ β => D.n) le_rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine aux_sym_5167.V.aux_sym_309.AuxNs2723.aux_sym_3449
      (aux_sym_3570 (h i (Finset.mem_insert_self i s))
          (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) (le_of_eq ?_)
    push_cast
    ring

private theorem aux_sym_10893 (m : ℕ) : (m : Submodule (aux_sym_7932 p) D.Field) ≤ 1 := by
  induction m with
  | zero => rw [Nat.cast_zero, Submodule.zero_eq_bot]; exact bot_le
  | succ m ih => rw [Nat.cast_succ, Submodule.add_eq_sup]; exact sup_le ih le_rfl

private theorem le_of_submodule_lem_13 {A B : Submodule (aux_sym_7932 p) D.Field} {x y : ℝ} (hA : A ≤ D.aux_decl_369 x)
    (hB : B ≤ D.aux_decl_369 y) :
    A * B ≤ D.aux_decl_369 (x + y) :=
  (mul_le_mul' hA hB).trans (D.aux_le_lem_8420 x y)

private def aux_sym_7570 (𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field) (a : ℕ) (P : AuxNs536 (aux_sym_7932 p) D.n (α ⊕ β)) : Prop :=
  ∃ R : AuxNs536 (aux_sym_7932 p) D.n (α ⊕ β), P ∈ submoduleDef_45 p _ (aux_sym_7932 p) (D.τ ∘ .inl) (D.γ a) ∧ P ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 D.k ∧
    R ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 D.k ∧ D.algHomDef_22 (P - coeffDef_24 p (aux_sym_7932 p) D.n (D.u a) * R) ∈
        (𝒞 a ⊔ D.aux_decl_31) * D.aux_decl_369 D.k

private def submoduleDef_10 (𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field) (a : ℕ) : Submodule (aux_sym_7932 p) D.Field :=
  Submodule.span (aux_sym_7932 p) (D.algHomDef_22 '' {P | D.aux_sym_7570 𝒞 a P})

private def submoduleProdDef_2 (𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field) (a j : ℕ) : Submodule (aux_sym_7932 p) D.Field :=
  Submodule.span (aux_sym_7932 p)
    {y | ∃ P : Fin j → AuxNs536 (aux_sym_7932 p) D.n (α ⊕ β), (∀ i, D.aux_sym_7570 𝒞 a (P i)) ∧ y =
        D.algHomDef_22 (∏ i, P i)}

private theorem le_of_submodule_lem_11 (𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field) (a : ℕ) :
    D.submoduleDef_10 𝒞 a ≤ D.aux_decl_369 ((D.N + 1) * D.k : ℕ) :=
  Submodule.span_le.2 (by rintro _ ⟨P, ⟨R, -, hP, -, -⟩, rfl⟩; exact D.aux_sym_7800 hP)

private theorem le_of_submodule_lem_65 (𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field) (a j : ℕ) :
    D.submoduleDef_10 𝒞 a ^ j ≤ D.submoduleProdDef_2 𝒞 a j := by
  induction j with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact Submodule.subset_span ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | succ j ih =>
    rw [pow_succ']
    refine (mul_le_mul' le_rfl ih).trans ?_
    rw [submoduleDef_10, submoduleProdDef_2, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨P₀, hP₀, rfl⟩, _, ⟨P, hP, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨Fin.cons P₀ P, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hP₀
      · simpa using hP i
    · rw [Fin.prod_univ_succ, map_mul]
      simp

private theorem le_of_submodule_lem_43 (𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field) (h𝒞 : D.submodule_aux_3 𝒞) {a : ℕ}
    (ha : a ≤ D.len) :
    (𝒞 a ⊔ D.aux_decl_31) ^ ((D.H + 2) ^ a) * D.aux_decl_369 (D.aux_sym_9082 a) ≤ D.aux_decl_369 D.auxDef_2926 := by
  refine (D.le_of_submodule_lem_13 ((pow_le_pow_left' (D.le_of_submodule_lem_54 𝒞 h𝒞 ha) _).trans (D.aux_le_lem_272 _))
    le_rfl).trans (D.aux_le_lem_24 ?_)
  have h := D.aux_le_lem_8944 ha
  have h' : (((D.H + 2) ^ a * ((D.N + 1) * D.k) + D.aux_sym_9082 a : ℕ) : ℝ) ≤ D.auxDef_2926 := by
    exact_mod_cast (by omega : (D.H + 2) ^ a * ((D.N + 1) * D.k) + D.aux_sym_9082 a ≤ D.auxDef_2926)
  push_cast at h' ⊢
  linarith

private theorem le_of_submodule_lem_51 (𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field) (h𝒞 : D.submodule_aux_3 𝒞) {a : ℕ}
    (ha : a ≤ D.len)
    (h_step_3455 : D.AuxNs4199 𝒞 a) :
    (𝒞 a ⊔ D.aux_decl_31) ^ ((D.H + 2) ^ a) * D.aux_decl_369 (D.aux_sym_9082 a) ≤ D.aux_decl_173 (3 * a) := by
  intro y hy
  obtain ⟨Q, -, hQ⟩ := D.aux_eq_lem_7603 (D.le_of_submodule_lem_43 𝒞 h𝒞 ha hy)
  exact ⟨Q, hQ, h_step_3455 y hy Q hQ⟩

private theorem aux_lem_21967 {i j : ℕ} (h : D.aux_sym_8607 i ≤ D.aux_sym_8607 j) : D.aux_decl_173 i ≤ D.aux_decl_173 j := by
  rintro y ⟨Q, hQ, hl⟩
  exact ⟨Q, hQ, mul_le_mul' (sup_le_sup_right h _) le_rfl hl⟩

private theorem prod_mem_of_submodule_lem_2 (𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field) (h𝒞 : D.submodule_aux_3 𝒞) {a : ℕ}
    (ha : a < D.len)
    (h_step_3455 : D.AuxNs4199 𝒞 a) (P : Fin ((D.H + 1) * (D.H + 2) ^ a) → AuxNs536 (aux_sym_7932 p) D.n (α ⊕ β))
    (hP : ∀ i, D.aux_sym_7570 𝒞 a (P i)) {z : D.Field} {aux_sym_490 : ℕ} (hz : z ∈ D.aux_decl_369 aux_sym_490)
    (hb : (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) + aux_sym_490 ≤ D.auxDef_2926) :
    D.algHomDef_22 (∏ i, P i) * z ∈ D.aux_decl_173 (3 * (a + 1)) := by
  choose R hR using hP
  have aux_sym_1012 : ∏ i, P i ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (((D.H + 1) * (D.H + 2) ^ a * D.k : ℕ) : ℝ) := by
    have := D.prod_mem_lem_31 Finset.univ P fun i _ => (hR i).2.1
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hgA := D.aux_sym_7800 aux_sym_1012
  have hy : D.algHomDef_22 (∏ i, P i) * z ∈ D.aux_decl_369 D.auxDef_2926 :=
    D.aux_le_lem_24 (by exact_mod_cast hb) (D.aux_le_lem_8420 _ _ (Submodule.mul_mem_mul hgA hz))
  have hz' : z ∈ D.aux_decl_369 D.auxDef_2926 := D.aux_le_lem_24
      (by exact_mod_cast (show aux_sym_490 ≤ D.auxDef_2926 by omega)) hz
  obtain ⟨Q, h_step_17269, hQ⟩ := D.aux_eq_lem_7603 hy
  obtain ⟨O, h_step_48944, hO⟩ := D.aux_eq_lem_7603 hz'
  obtain ⟨aux_sym_3342, h_step_19552, h_step_31429⟩ := D.aux_lem_4706 hgA
  refine ⟨Q, hQ, ?_⟩
  have aux_sym_10464 : 2 ≤ D.auxDef_2926 := by
    have hh : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
    have hw : 1 ≤ D.aux_decl_97 := Nat.mul_pos (by omega) (by omega)
    unfold auxDef_2926
    calc 2 = 2 * 1 * 1 := by norm_num
      _ ≤ 2 * D.aux_decl_97 * (D.H + 2) ^ (2 * D.len) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hw) hh
  obtain ⟨hn1, hn2, hn3, h_step_29335, h_step_42187, h_step_40982, h_step_34422⟩ := aux_le_lem_8312 (t := D.t) aux_sym_10464
    (show (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) ≤ D.auxDef_2926 by omega) D.aux_le_lem_9225
  set aux_sym_5053 := (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) with h_step_11398
  set b := (D.n * D.N + 1) * aux_sym_5053 + 1 with hb'
  have hrel : aux_sym_3342 * O = D.coeffDef_34 ^ (D.n * aux_sym_5053) * Q := by
    apply IsFractionRing.injective (AuxNs536 (aux_sym_7932 p) D.n α) D.Field
    rw [map_mul, map_mul, map_pow, h_step_31429, hO, hQ, show D.auxDef_9520 = D.n * D.auxDef_2926 from rfl]
    ring
  have hst : D.algHomDef_34 (D.T (∏ i, P i)) ∈ D.aux_sym_8607 (3 * a + 2) :=
    D.prod_mem_of_submodule_lem_4 𝒞 h𝒞 ha h_step_3455 P R hR
  have h_step_2843 : 2 * b ≤ D.k' :=
    hn1.trans ((Nat.le_self_pow (by norm_num) _ : D.c ≤ D.c ^ 3).trans D.fld_2196)
  have h_step_51502 : ∏ i, P i ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (b : ℝ) := by
    have h1 : (D.H + 1) * (D.H + 2) ^ a * D.k ≤ aux_sym_5053 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h2 : aux_sym_5053 ≤ (D.n * D.N + 1) * aux_sym_5053 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h3 : (D.H + 1) * (D.H + 2) ^ a * D.k ≤ b := by omega
    exact aux_sym_5167.V.aux_sym_309.AuxNs2723.aux_sym_3449 aux_sym_1012 (by exact_mod_cast h3)
  have h_step_12068 : aux_sym_3342 ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (b : ℝ) :=
    aux_sym_5167.V.aux_sym_309.AuxNs2723.aux_sym_3449 h_step_19552
        (by exact_mod_cast (show (D.n * D.N + 1) * aux_sym_5053 ≤ b by omega))
  have aux_sym_6778 := D.transfer (by omega) h_step_2843 hn2 h_step_51502 h_step_12068 h_step_31429.symm
  have h_step_49645 : D.aux_sym_8958 aux_sym_3342 * D.aux_sym_8958 O = D.aux_sym_8958 D.coeffDef_34 ^ (D.n * aux_sym_5053) * D.aux_sym_8958 Q := by
    rw [← map_mul, hrel, map_mul, map_pow]
  have aux_sym_8526 : D.aux_sym_8958 D.coeffDef_34 ^ (D.n * (2 * b) + D.n * aux_sym_5053) * D.aux_sym_8958 Q =
      D.algHomDef_34 (D.T (∏ i, P i)) * (D.aux_sym_8958 O * D.aux_sym_8958
          D.coeffDef_34 ^ (D.n * aux_sym_5053 + D.n * (2 * b - 1))) -
        (D.aux_sym_8958 D.coeffDef_34 ^ (D.n * aux_sym_5053 + D.n * (2 * b - 1)) * D.algHomDef_34 (D.T (∏ i, P i)) -
          D.aux_sym_8958 D.coeffDef_34 ^ (D.n * (2 * b)) * D.aux_sym_8958 aux_sym_3342) * D.aux_sym_8958 O := by
    linear_combination (-(D.aux_sym_8958 D.coeffDef_34 ^ (D.n * (2 * b)))) * h_step_49645
  have h_step_21740 : D.aux_sym_8958 O ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (((D.n * D.N + 1) * D.auxDef_2926 : ℕ) : ℝ) :=
    D.aux_mem_lem_1239 (by rw [Pi.one_comp]; exact h_step_48944)
  have h_step_5457 := aux_sym_3570 h_step_21740 (aux_mem_lem_1507 D.aux_mem_lem_2658 (D.n * aux_sym_5053 + D.n * (2 * b - 1)))
  have hmem : D.aux_sym_8958 D.coeffDef_34 ^ (D.n * (2 * b) + D.n * aux_sym_5053) * D.aux_sym_8958 Q ∈
      (D.aux_sym_8607 (3 * a + 2) ⊔ D.submoduleDef_32) * submoduleDef_45 p _ (aux_sym_7932 p) 1 ((2 * D.c ^ 2 : ℕ) : ℝ) := by
    rw [aux_sym_8526]
    refine sub_mem ?_ ?_
    · refine mem_of_submodule_lem_71 le_rfl ?_ (Submodule.mul_mem_mul (Submodule.mem_sup_left hst) h_step_5457)
      exact_mod_cast h_step_29335
    · refine mem_of_submodule_lem_71 le_sup_right ?_ (mem_of_submodule_lem_61 aux_sym_6778 h_step_21740)
      exact_mod_cast hn3
  have hB : D.aux_sym_8958 Q ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (D.c : ℝ) :=
    aux_sym_5167.V.aux_sym_309.AuxNs2723.aux_sym_3449 (D.aux_mem_lem_1239 (by rw [Pi.one_comp]; exact h_step_17269))
      (by exact_mod_cast h_step_40982)
  have h_step_10698 : D.aux_sym_8958 Q ∈ submoduleDef_45 p _ (aux_sym_7932 p) D.τ (D.c : ℝ) :=
    aux_sym_5167.V.aux_sym_309.AuxNs2723.aux_sym_3449 (D.aux_mem_lem_1239
      (D.aux_mem_lem_955 (ω := D.τ ∘ fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool))
          (t := D.t)
        (Nat.cast_nonneg _) (fun l => (D.fld_854 _).2) h_step_17269)) (by exact_mod_cast h_step_34422)
  have hcan := D.aux_mem_lem_1223 (j := 3 * a + 2) (by omega) h_step_42187 le_rfl hB h_step_10698 hmem
  rw [show 3 * (a + 1) = 3 * a + 2 + 1 by ring]
  have h1 : D.aux_sym_8958 Q * 1 ∈ (D.aux_sym_8607 (3 * a + 2 + 1) ⊔ D.submoduleDef_32) * submoduleDef_45 p _ (aux_sym_7932 p) 1
      ((D.c ^ 2 : ℕ) : ℝ) :=
    Submodule.mul_mem_mul (Submodule.mem_sup_left hcan) (aux_mem_lem_2416 (by positivity))
  rwa [mul_one] at h1

theorem of_submodule_lem_32 (𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field) (h𝒞 : D.submodule_aux_3 𝒞) {a : ℕ} (ha : a < D.len)
    (h_step_3455 : D.AuxNs4199 𝒞 a) : D.AuxNs4199 𝒞 (a + 1) := by
  intro y hy Q hQ
  suffices hg : y ∈ D.aux_decl_173 (3 * (a + 1)) by
    obtain ⟨Q', hQ', hl⟩ := hg
    have : Q = Q' := IsFractionRing.injective (AuxNs536 (aux_sym_7932 p) D.n α) D.Field (hQ.trans hQ'.symm)
    subst this
    exact hl
  have hM : (D.H + 2) ^ (a + 1) = (D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a := by
    rw [pow_succ]; ring
  have h_step_26664 : ((D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a) * D.aux_decl_97 + D.aux_sym_9082 (a + 1) ≤
      D.aux_sym_9082 a := by
    have h := D.aux_le_lem_3246 ha
    have : ((D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a) * D.aux_decl_97 ≤
        D.aux_decl_97 * ((D.H + 1) * (D.H + 2) ^ (a + 1)) := by
      rw [← hM, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    omega
  have h_step_40683 : D.aux_sym_9082 a ≤ D.auxDef_2926 := by
    have := D.aux_le_lem_8944 ha.le; omega
  have h_step_20801 : (D.N + 1) * D.k + D.k ≤ D.aux_decl_97 := D.aux_le_lem_10655
  have h_step_55572 : D.aux_decl_369 D.k ≤ D.aux_decl_369 D.k := le_rfl
  have h_step_13688 : D.submoduleDef_10 𝒞 a * D.aux_decl_369 D.k ≤ D.aux_decl_369 D.aux_decl_97 :=
    (D.le_of_submodule_lem_13 (D.le_of_submodule_lem_11 𝒞 a) h_step_55572).trans (D.aux_le_lem_24 (by exact_mod_cast h_step_20801))
  have h_step_35996 : (𝒞 a ⊔ D.aux_decl_31) * D.aux_decl_369 D.k ≤ D.aux_decl_369 D.aux_decl_97 := D.le_of_submodule_lem_4 𝒞 h𝒞 ha.le
  have h_step_38512 : ∀ {Z : Submodule (aux_sym_7932 p) D.Field} {x : ℕ}, Z ≤ D.aux_decl_369 x → ∀ j : ℕ, Z ^ j ≤
      D.aux_decl_369 (j * x : ℕ) :=
    fun aux_sym_5944 j => (pow_le_pow_left' aux_sym_5944 j).trans ((D.aux_le_lem_272 j).trans (by push_cast; exact le_rfl))
  have hsup : 𝒞 (a + 1) ⊔ D.aux_decl_31 ≤
      D.submoduleDef_10 𝒞 a * D.aux_decl_369 D.k ⊔ (𝒞 a ⊔ D.aux_decl_31) * D.aux_decl_369 D.k := by
    intro q hq
    obtain ⟨P, R, o, v, hPR, ho, aux_sym_6589, rfl⟩ := D.aux_lem_13075 𝒞 h𝒞 ha hq
    exact Submodule.mem_sup.2 ⟨_, Submodule.mul_mem_mul
        (Submodule.subset_span ⟨P, ⟨R, hPR⟩, rfl⟩) ho, v, aux_sym_6589, rfl⟩
  refine ((mul_le_mul' (pow_le_pow_left' hsup _) le_rfl).trans ?_) hy
  rw [← Submodule.add_eq_sup, add_pow, Finset.sum_mul, hM]
  refine Finset.sum_induction _ (· ≤ D.aux_decl_173 (3 * (a + 1)))
    (fun A B hA hB => by rw [Submodule.add_eq_sup]; exact sup_le hA hB)
    (by rw [Submodule.zero_eq_bot]; exact bot_le) fun j hj => ?_
  have h_step_27819 : j ≤ (D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a :=
      Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  refine (mul_le_mul' (mul_le_mul' le_rfl (D.aux_sym_10893 _)) le_rfl).trans ?_
  rw [mul_one]
  generalize hL : (D.H + 1) * (D.H + 2) ^ a = L at h_step_27819 h_step_26664 ⊢
  generalize hm : (D.H + 2) ^ a = m at h_step_27819 h_step_26664 ⊢
  rcases le_or_gt j L with h_step_316 | h_step_316
  ·
    obtain ⟨r, hr⟩ : ∃ r, m + L - j = m + r := ⟨L - j, by omega⟩
    have e : (D.submoduleDef_10 𝒞 a * D.aux_decl_369 D.k) ^ j *
        ((𝒞 a ⊔ D.aux_decl_31) * D.aux_decl_369 D.k) ^ (m + L - j) *
        D.aux_decl_369 (D.aux_sym_9082 (a + 1)) = (𝒞 a ⊔ D.aux_decl_31) ^ m * (D.aux_decl_369 D.k ^ m *
          ((𝒞 a ⊔ D.aux_decl_31) * D.aux_decl_369 D.k) ^ r * (D.submoduleDef_10 𝒞 a * D.aux_decl_369 D.k) ^ j *
            D.aux_decl_369 (D.aux_sym_9082 (a + 1))) := by
      rw [hr, pow_add, mul_pow]; ring
    rw [e]
    refine (mul_le_mul' le_rfl ?_).trans
        ((show (𝒞 a ⊔ D.aux_decl_31) ^ m * D.aux_decl_369 (D.aux_sym_9082 a) ≤ D.aux_decl_173 (3 * a) by
      rw [← hm]; exact D.le_of_submodule_lem_51 𝒞 h𝒞 ha.le h_step_3455).trans
      (D.aux_lem_21967 (D.aux_le_lem_9067 a)))
    refine (D.le_of_submodule_lem_13 (D.le_of_submodule_lem_13 (D.le_of_submodule_lem_13 (h_step_38512 h_step_55572 m) (h_step_38512 h_step_35996 r)) (h_step_38512 h_step_13688 j))
        le_rfl).trans
      (D.aux_le_lem_24 ?_)
    have : m * D.k + r * D.aux_decl_97 + j * D.aux_decl_97 + D.aux_sym_9082 (a + 1) ≤ D.aux_sym_9082 a := by
      have h1 : m * D.k ≤ m * D.aux_decl_97 := Nat.mul_le_mul_left _ (by omega)
      have h2 : r * D.aux_decl_97 + j * D.aux_decl_97 = L * D.aux_decl_97 := by rw [← Nat.add_mul]; congr 1; omega
      have h3 : (m + L) * D.aux_decl_97 = m * D.aux_decl_97 + L * D.aux_decl_97 := Nat.add_mul _ _ _
      omega
    exact_mod_cast this
  ·
    obtain ⟨s, rfl⟩ : ∃ s, j = L + s := ⟨j - L, by omega⟩
    have e : (D.submoduleDef_10 𝒞 a * D.aux_decl_369 D.k) ^ (L + s) *
        ((𝒞 a ⊔ D.aux_decl_31) * D.aux_decl_369 D.k) ^ (m + L - (L + s)) *
        D.aux_decl_369 (D.aux_sym_9082 (a + 1)) = D.submoduleDef_10 𝒞 a ^ L * (D.aux_decl_369 D.k ^ L *
          (D.submoduleDef_10 𝒞 a * D.aux_decl_369 D.k) ^ s * ((𝒞 a ⊔ D.aux_decl_31) * D.aux_decl_369 D.k) ^ (m - s) *
            D.aux_decl_369 (D.aux_sym_9082 (a + 1))) := by
      rw [show m + L - (L + s) = m - s by omega, pow_add, mul_pow]; ring
    rw [e]
    have h_step_5096 : (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) +
        (L * D.k + s * D.aux_decl_97 + (m - s) * D.aux_decl_97 + D.aux_sym_9082 (a + 1)) ≤ D.auxDef_2926 := by
      rw [hL]
      have h1 : (D.N + 1) * (L * D.k) + L * D.k ≤ L * D.aux_decl_97 := by
        have := Nat.mul_le_mul_left L h_step_20801
        have e1 : L * ((D.N + 1) * D.k + D.k) = (D.N + 1) * (L * D.k) + L * D.k := by ring
        omega
      have h2 : s * D.aux_decl_97 + (m - s) * D.aux_decl_97 = m * D.aux_decl_97 := by
        rw [← Nat.add_mul]; congr 1; omega
      have h3 : (m + L) * D.aux_decl_97 = m * D.aux_decl_97 + L * D.aux_decl_97 := Nat.add_mul _ _ _
      omega
    have h_step_26873 : D.aux_decl_369 D.k ^ L * (D.submoduleDef_10 𝒞 a * D.aux_decl_369 D.k) ^ s *
        ((𝒞 a ⊔ D.aux_decl_31) * D.aux_decl_369 D.k) ^ (m - s) * D.aux_decl_369 (D.aux_sym_9082 (a + 1)) ≤
          D.aux_decl_369 (L * D.k + s * D.aux_decl_97 + (m - s) * D.aux_decl_97 + D.aux_sym_9082 (a + 1) : ℕ) :=
      (D.le_of_submodule_lem_13 (D.le_of_submodule_lem_13 (D.le_of_submodule_lem_13 (h_step_38512 h_step_55572 L) (h_step_38512 h_step_13688 s)) (h_step_38512 h_step_35996 (m - s)))
          le_rfl).trans
        (D.aux_le_lem_24 (by push_cast; exact le_rfl))
    refine (mul_le_mul' (D.le_of_submodule_lem_65 𝒞 a L) h_step_26873).trans ?_
    refine Submodule.mul_le.2 fun x hx z hz => ?_
    refine Submodule.span_induction (p := fun x _ => x * z ∈ D.aux_decl_173 (3 * (a + 1))) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨P, hP, rfl⟩
      subst hL
      exact D.prod_mem_of_submodule_lem_2 𝒞 h𝒞 ha h_step_3455 P hP hz h_step_5096
    · rw [zero_mul]; exact (D.aux_decl_173 (3 * (a + 1))).zero_mem
    · intro x y _ _ hx hy
      rw [add_mul]; exact add_mem hx hy
    · intro r x _ hx
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

end AuxStruct29
end aux_sym_5167.AuxNs1036.AuxNs793
