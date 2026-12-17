import Proofs.MvPolynomial.MvpolyPolyMatrix205

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.AuxNs1699
open MvPolynomial hiding funext
open aux_sym_9078.F AuxNs2731 aux_sym_6157
open AuxNs222 (aux_sym_60 of_mvpoly_complex_lem_71 ev aux_le_lem_4908)

variable {G A ι : Type} [Group G] [MulAction G A] [Fintype ι] {T : aux_sym_6157 G A} {z : A → ι → ℂ} {a b N r k w n e c : ℕ} {g : G}
  {W W' B Y : Set A}
theorem of_complex_lem_808 {τ : Type} {s s' : A → τ → ℂ} (h : mvpolyComplexEvalDef_9 W s) (l : ∀ y ∈ W, ∃ y' ∈ W', ∃ c : ℂ, s y = c • s' y') : mvpolyComplexEvalDef_9 W' s' :=
  fun j P p q => h j P p fun y m => by
    obtain ⟨y', m', c, e⟩ := l y m
    rw [e]; exact (aux_sym_8648.aux_sym_43 p c _).trans (mul_eq_zero_of_right _ (q y' m'))
def aux_sym_9784 (z : A → ι → ℂ) (W : Set A) (n : ℕ) : Prop := ∃ I : Fin n → ι, mvpolyComplexEvalDef_9 W fun y => z y ∘ I
theorem aux_sym_9784.mono (h : aux_sym_9784 z W n) (l : W ⊆ W') : aux_sym_9784 z W' n := h.imp fun _ p => of_complex_lem_808 p fun y m => ⟨y, l m, 1, (one_smul _ _).symm⟩
theorem aux_sym_192 (l : g ∈ T.aux_sym_5109 r) (e : a + 2 * r ≤ b) (h : ∀ x ∈ B, g • x ∈ aux_sym_6407 (T.Γ a) Y) : ∀ x ∈ aux_sym_6407 (T.Γ b) B, g • x ∈ aux_sym_6407 (T.Γ a) Y := by
  rintro _ ⟨γ, p, x, m, rfl⟩
  simpa [mul_smul] using aux_sym_2610 (T.aux_sym_4629 r a b e g l γ p) (h x m)
theorem subgroup_mem_lem_4 (s : T.aux_sym_995 a W) (l : B ⊆ W) (aux_sym_2926 : ∀ α : G, (∀ x ∈ B, α • x ∈ W) → α ∈ T.aux_sym_5109 r) : ∃ H : Subgroup G,
    (∀ α : G, (∀ x ∈ B, α • x ∈ aux_sym_6407 (T.Γ (a + 2 * r)) B) → α ∈ H) ∧ ∀ h ∈ H, ∀ x ∈ B, h • x ∈ W := by
  have c1 : ∀ h ∈ Submonoid.closure {α : G | ∀ x ∈ B, α • x ∈ aux_sym_6407 (T.Γ (a + 2 * r)) B}, ∀ α : G, (∀ x ∈ B, α • x ∈ W) →
      ∀ x ∈ B, (α * h) • x ∈ W := fun h m => by
    induction m using Submonoid.closure_induction with
    | mem h m => exact fun α p x q => mul_smul α h x ▸ aux_subset_lem_97 s (aux_sym_192 (aux_sym_2926 α p) le_rfl (fun x q => aux_subset_lem_204 (p x q)) _ (m x q))
    | one => simp only [mul_one]; exact fun _ p => p
    | mul u v _ _ p q => exact fun α t => mul_assoc α u v ▸ q _ (p α t)
  have c2 := fun (h : G) m => one_mul h ▸ c1 h m 1 fun x q => (one_smul G x).symm ▸ l q
  refine ⟨⟨Submonoid.closure _, fun {δ} m => ?_⟩, fun α p => Submonoid.subset_closure p, c2⟩
  obtain ⟨S, hS⟩ := T.fin r (a + 2 * r)
  choose t t1 t2 using fun n : ℕ => hS _ (aux_sym_2926 _ (c2 _ (pow_mem m n)))
  obtain ⟨i, j, lt, q⟩ := S.finite_toSet.exists_lt_map_eq_of_forall_mem t1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have := mul_mem (t2 i) (inv_mem (t2 (i + j + 1)))
  rw [show δ⁻¹ = δ ^ j * (δ ^ i * (t i)⁻¹ * (δ ^ (i + j + 1) * (t (i + j + 1))⁻¹)⁻¹) by rw [← q]; group]
  exact mul_mem (pow_mem m j) (Submonoid.subset_closure fun x p => ⟨_, this, x, p, rfl⟩)
theorem aux_decl_293 {H : Subgroup G} (aux_sym_6643 : 0 < w) (aux_sym_1303 : a ≤ b) (bN : b ≤ N) (s : T.aux_sym_8288 N B) (l : T.Γ b ≤ H)
    (h : ∀ δ ∈ T.Γ a, (∀ x ∈ B, δ • x ∈ aux_sym_6407 (T.Γ b) B) → δ ∈ H) : ∃ C, ∀ K m, aux_decl_267 (T.F a (K + w * C)) B m →
      aux_decl_267 (T.F b K) (aux_sym_6407 (T.Γ a ⊓ H) B) ((T.Γ b).relIndex (T.Γ a ⊓ H) * m) := by
  classical
  obtain ⟨σ, r1, r2, aux_sym_1252⟩ := aux_lem_184 (T.aux_sym_4077 (T.aux_sym_11006 a) b)
  have aux_sym_3044 := (aux_sym_4552 bN s.1).1
  obtain ⟨y, aux_sym_2778, y2⟩ := Set.not_subset.1 fun u => by
    obtain ⟨_, ⟨p, rfl⟩, v⟩ := (T.aux_decl_215 (Set.finite_range fun p : {q // σ q ∈ H} × {q // σ q ∉ H} =>
      {x | ((σ p.2)⁻¹ * σ p.1) • x ∈ aux_sym_6407 (T.Γ b) B}) (by
        rintro _ ⟨p, rfl⟩; exact aux_sym_10945 (T.aux_sym_11006 a _ (mul_mem (inv_mem (r1 _)) (r1 _))) bN aux_sym_3044)).2 B s u
    exact p.2.2 (by simpa using mul_mem p.1.2 (inv_mem (h _ (mul_mem (inv_mem (r1 _)) (r1 _)) v)))
  obtain ⟨C, χ, x⟩ := aux_decl_102 (T.aux_decl_215 (Set.finite_range fun q : {q // σ q ∉ H} => {x | (σ q)⁻¹ • x ∈ aux_sym_6407 (T.Γ b) B}) (by
      rintro _ ⟨p, rfl⟩; exact aux_sym_10945 (T.aux_sym_11006 a _ (inv_mem (r1 _))) le_rfl aux_sym_3044)).1 (fun q : {q // σ q ∈ H} => σ q • y)
    (fun q => ⟨T.mem _ _ (aux_subset_lem_165 s.1 aux_sym_2778), by rintro ⟨_, ⟨p, rfl⟩, u⟩; exact y2 ⟨_, ⟨(q, p), rfl⟩, by simpa [mul_smul] using u⟩⟩)
    (aux_eq_lem_9986 (β := 1) (by simpa using fun q _ => T.anti a.zero_le (r1 q)) (by simpa using fun _ z => T.anti b.zero_le z)
      (fun q q' u => Subtype.ext (aux_sym_1252 _ _ u)) (aux_subset_lem_165 s.1 aux_sym_2778)) w aux_sym_6643
  refine ⟨C, fun K m u => aux_lem_29511 (m := Fintype.card {q // σ q ∈ H} * m) (fun f hf => ?_) (Nat.mul_le_mul_right _ (card_le_lem_217
    (T.aux_sym_4077 (H := T.Γ a ⊓ H) (fun g p => T.aux_sym_11006 a g p.1) b) (fun q : {q // σ q ∈ H} => σ q) (fun q => ⟨r1 _, q.2⟩) fun q q' u => Subtype.ext (aux_sym_1252 _ _ u))) subset_rfl⟩
  obtain ⟨c, c0, v⟩ := aux_sym_8648.complex_sum_ne_zero_of_card_lem u _ (fun i t => trace r1 r2 aux_sym_1252 ((T.aux_sym_5355 b).aux_sym_8744.mul _ _ _ (hf t) _ (x i).1)) (by simp)
  have aux_sym_1305 := aux_sym_113 (T.aux_sym_5355 b).aux_sym_8744 hf c
  have := aux_decl_179 (T.aux_sym_5355 N).aux_sym_8744 (aux_lem_25487 (T.aux_sym_5355 N) s) (fun i j : {q // σ q ∈ H} => aux_sym_1349 (T.aux_sym_11006 a _ (r1 j)) bN (x i).1)
    (fun j => aux_sym_1349 (T.aux_sym_11006 a _ (r1 j)) bN aux_sym_1305) aux_sym_2778 (fun i j => (aux_lem_18539 (aux_subset_lem_165 s.1 aux_sym_2778)).trans ((x i).2.2 j)) fun y m i => by
      rw [← v i y m]
      simp only [Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm, ← Fintype.sum_subtype_add_sum_subtype fun q => σ q ∈ H, Finset.sum_eq_zero (s := (Finset.univ : Finset {q // σ q ∉ H}))
        fun q _ => by simp [aux_sym_120, (x i).2.1 (σ q • y) ⟨_, ⟨q, rfl⟩, aux_subset_lem_204 (by simpa using m)⟩], add_zero]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [aux_sym_120, Pi.mul_apply, pow_add, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
  refine ⟨c, c0, ?_⟩
  rintro _ ⟨g, p, y, m, rfl⟩
  obtain ⟨q, t⟩ := r2 g p.1
  simpa [mul_smul] using (aux_sym_1305.2 _ t _ (T.mem (σ q) y (aux_subset_lem_165 s.1 m))).trans (mul_eq_zero_of_right _
    ((aux_lem_18539 (aux_subset_lem_165 s.1 m)).1 (this ⟨q, by simpa using H.mul_mem (inv_mem (l t)) p.2⟩ y m)))

structure aux_sym_10992 (T : aux_sym_6157 G A) (z : A → ι → ℂ) (w : ℕ) : Prop where
  aux_sym_6643 : 0 < w
  aux_sym_4243 : ∀ i, (z · i) ∈ T.F 0 w
  ne : ∀ y ∈ T.Ω, ∃ i, z y i ≠ 0
  int : ∀ a k, ∀ f ∈ T.F a (w * k), mvpolyPolyComplexDef_16 T.Ω k f z
  aux_sym_5100 : complexDef_171
  aux_sym_5336 : AuxNs249
  aux_sym_5555 : AuxNs452
variable (Z : aux_sym_10992 T z w)
include Z
theorem aux_iff_lem_1833 (s : T.aux_sym_8288 a W) : n ≤ T.aux_sym_3558 a W ↔ aux_sym_9784 z W (n + 1) := by
  have M := T.aux_sym_5355 a
  refine (iff_of_complex_lem_57 Z.aux_sym_5336 Z.aux_sym_5555 T.aux_sym_6806 M.aux_sym_5355.1 s n).trans ⟨fun ⟨I, p⟩ => Z.aux_sym_5100 _ _ _ _ _ _ _ _ _ M.aux_sym_8744 (aux_lem_25487 M s) M.aux_sym_5355.2.1 Z.aux_sym_6643 (fun _ => M.aux_sym_5355.2.2 _)
    (fun i => aux_sym_1966 a.zero_le (Z.aux_sym_4243 i)) p fun f q => (Z.int _ _ f q).imp fun P u => ⟨u.1, u.2.1, fun y m => u.2.2 y (aux_subset_lem_165 s.1 m)⟩,
    fun ⟨I, p⟩ => Z.aux_sym_5100 _ _ _ _ _ _ _ _ _ M.aux_sym_8744 (aux_lem_25487 M s) Z.aux_sym_6643 M.aux_sym_5355.2.1 (fun _ => aux_sym_1966 a.zero_le (Z.aux_sym_4243 _)) M.aux_sym_5355.2.2 p fun f q => ?_⟩
  obtain ⟨P, u, v⟩ := M.full _ f q
  refine ⟨_, Polynomial.monic_X_sub_C P, fun m => ?_, fun y m => by simp [v y (aux_subset_lem_165 s.1 m)]⟩
  rw [Polynomial.natDegree_X_sub_C]
  rcases m with _ | _ | m
  · simpa using u.neg
  · simpa using isHomogeneous_one _ _
  · simpa [Polynomial.coeff_X] using isHomogeneous_zero _ _ _
theorem aux_lem_4799 (l : B ⊆ T.Ω) (h : aux_sym_9784 z (aux_sym_6407 (T.Γ a) B) n) : aux_sym_9784 z B n := h.imp fun I p => of_complex_lem_808 p (by
  rintro _ ⟨γ, q, x, m, rfl⟩
  exact ⟨x, m, _, funext fun i => (Z.aux_sym_4243 _).2 γ (T.anti a.zero_le q) x (l m)⟩)
theorem aux_lem_6940 (s : T.aux_sym_8288 N B) (l : g ∈ T.aux_sym_5109 r) (e : 2 * r ≤ N) (h : aux_sym_9784 z B n) : aux_sym_9784 (fun y i => T.aux_sym_120 g w (z · i) y) B n := by
  obtain ⟨I, p⟩ := h
  refine Z.aux_sym_5100 _ _ _ _ _ _ _ _ _ (T.aux_sym_5355 N).aux_sym_8744 (aux_lem_25487 (T.aux_sym_5355 N) s) Z.aux_sym_6643 Z.aux_sym_6643 (fun _ => aux_sym_1966 N.zero_le (Z.aux_sym_4243 _))
    (fun i => aux_sym_1349 l (by omega) (Z.aux_sym_4243 i)) p fun f q => (Z.int _ _ _ (aux_sym_1349 (T.inv _ _ l) le_rfl q)).imp fun P u =>
      ⟨u.1, u.2.1, fun y m => ?_⟩
  have o := aux_subset_lem_165 s.1 m
  have aux_sym_3336 := pow_ne_zero w (T.aux_sym_7843 g g y o).1
  have aux_sym_7167 : T.J 1 y = 1 := by simpa [(T.aux_sym_7843 1 1 y o).1] using (T.aux_sym_7843 1 1 y o).2
  have v := u.2.2 _ (T.mem g y o)
  rw [aux_eq_lem_3391 o, inv_mul_cancel, pow_mul, show z (g • y) = T.J g y ^ w • fun i => T.aux_sym_120 g w (z · i) y from
    funext fun i => (mul_div_cancel₀ _ aux_sym_3336).symm, show T.aux_sym_120 1 (w * w) f y = f y by simp [aux_sym_120, aux_sym_7167]] at v
  exact (mul_eq_zero.1 ((aux_sym_8648.sc₂ u.2.1 _ _ _).symm.trans v)).resolve_left (pow_ne_zero _ aux_sym_3336)
theorem aux_decl_171 {H : Subgroup G} {β : G} {r' : ℕ} (s : T.aux_sym_8288 N B) (l : ∀ h ∈ H, h ∈ T.aux_sym_5109 r ∧ β * h * β⁻¹ ∈ T.Γ 0 ∧ ∀ x ∈ B, h • x ∈ Y)
    (l' : β ∈ T.aux_sym_5109 r') (e1 : 2 * r' ≤ b) (e2 : b + 2 * r ≤ N) (rk : aux_sym_9784 z B (e + 1)) :
    ∃ C, ∀ k, aux_sym_1561 (T.F b (w * k + w * C)) Y ((T.Γ b).relIndex H * (k + e).choose e) := by
  obtain ⟨ρ, r1, r2, aux_sym_1252⟩ := aux_lem_184 (T.aux_sym_4077 (fun h m => (l h m).1) b)
  obtain ⟨I, p⟩ := aux_lem_6940 Z s l' (by omega) rk
  obtain ⟨y, aux_sym_2778⟩ := s.2.1
  obtain ⟨C, χ, x⟩ := aux_decl_102 (T.aux_sym_6806 _ _ _ _ _ (T.aux_sym_5355 b).aux_sym_5355.1).1.empty (fun q => ρ q • y) (fun q => ⟨T.mem _ _ (aux_subset_lem_165 s.1 aux_sym_2778), id⟩)
    (aux_eq_lem_9986 (fun q => (l _ (r1 q)).2.1) (T.aux_sym_4629 r' 0 b (by omega) β l') aux_sym_1252 (aux_subset_lem_165 s.1 aux_sym_2778)) w Z.aux_sym_6643
  have aux_sym_10448 := fun i => aux_sym_1349 (b := b) l' (by omega) (Z.aux_sym_4243 (I i))
  refine ⟨C, fun k => of_mvpoly_complex_lem_71 (T.aux_sym_5355 b).aux_sym_8744 aux_sym_10448 (fun i => (x i).1) fun P h v => funext fun q => p k _ (h q) fun y m => (ev _ _ y).symm.trans
    (aux_decl_179 (T.aux_sym_5355 N).aux_sym_8744 (aux_lem_25487 (T.aux_sym_5355 N) s) (fun j i => aux_sym_1349 (l _ (r1 j)).1 e2 (x i).1) (fun i => aux_sym_1966 (by omega) (AuxNs222.aux_sym_208 (T.aux_sym_5355 b).aux_sym_8744 aux_sym_10448 (h i)))
      aux_sym_2778 (fun j i => ((aux_lem_18539 (aux_subset_lem_165 s.1 aux_sym_2778)).trans ((x i).2.2 j)).trans ne_comm) (fun y m j => ?_) q y m)⟩
  have o := aux_subset_lem_165 s.1 m
  have aux_sym_3336 := (T.aux_sym_7843 β (ρ j) y o).1
  have u := v _ ((l _ (r1 j)).2.2 y m)
  rw [Finset.sum_apply] at u
  refine (mul_eq_zero.1 ((Finset.mul_sum _ _ (T.J (ρ j) y ^ (w * C) * (T.J (ρ j) y ^ w) ^ k)).trans
    (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) u))).resolve_left (by simp [aux_sym_3336])
  rw [Pi.mul_apply, ev, ev, show (fun i => T.aux_sym_120 β w (z · (I i)) (ρ j • y)) = T.J (ρ j) y ^ w • fun i => T.aux_sym_120 β w (z · (I i)) y from
    funext fun i => aux_eq_lem_8152 (Z.aux_sym_4243 _) (l _ (r1 j)).2.1 o]
  refine Eq.trans ?_ (congrArg (· * _) (aux_sym_8648.aux_sym_43 (h i) _ _)).symm
  rw [aux_sym_120, mul_mul_mul_comm, mul_div_cancel₀ _ (pow_ne_zero _ aux_sym_3336), mul_comm]; rfl
def aux_sym_5701 (T : aux_sym_6157 G A) (a : ℕ) (W : Set A) : Prop := ∃ r, ∀ (α : G) N B, a ≤ N → T.aux_sym_8288 N B → B ⊆ W → W ⊆ aux_sym_6407 (T.Γ a) B →
  (∀ x ∈ B, α • x ∈ W) → α ∈ T.aux_sym_5109 r
variable (fx : ∀ H : Subgroup G, (∃ r, ∀ h ∈ H, h ∈ T.aux_sym_5109 r) → ∃ β, ∀ h ∈ H, β * h * β⁻¹ ∈ T.aux_sym_5109 c) {S : Finset G}
  (hS : ∀ g ∈ T.aux_sym_5109 c, ∃ t ∈ S, g * t⁻¹ ∈ T.Γ 0)
include fx hS
theorem aux_sym_204 (s : T.aux_sym_8288 a W) (s0 : T.aux_sym_8288 N B) (aux_sym_5446 : a ≤ N) (l : B ⊆ W) (l' : W ⊆ aux_sym_6407 (T.Γ a) B) (aux_sym_2926 : aux_sym_5701 T a W) {τ : Type} [Fintype τ]
    (α : τ → G) (hα : ∀ i, ∀ x ∈ B, α i • x ∈ W) (inj : ∀ i j, α i * (α j)⁻¹ ∈ T.Γ a → i = j) (rk : aux_sym_9784 z W (e + 1)) :
    ∃ d C, Fintype.card τ ≤ 2 * S.card * d ∧ ∀ k, aux_sym_1561 (T.F a (w * (k + C))) W (d * (k + e).choose e) := by
  classical
  have S0 : 0 < S.card := let ⟨β, h⟩ := fx ⊥ ⟨0, fun h m => T.aux_sym_11006 0 h (bot_le (a := T.Γ 0) m)⟩
    let ⟨t, m, _⟩ := hS _ (h 1 (one_mem _)); Finset.card_pos.2 ⟨t, m⟩
  rcases lt_or_ge (Fintype.card τ) S.card with lt | ge
  · obtain ⟨I, p⟩ := rk
    exact ⟨1, 0, by omega, fun k => of_mvpoly_complex_lem_71 (T.aux_sym_5355 a).aux_sym_8744 (fun i => aux_sym_1966 a.zero_le (Z.aux_sym_4243 (I i))) (g := fun _ _ => 1) (fun _ => (T.aux_sym_5355 a).aux_sym_8744.aux_sym_2745 1)
      fun P h v => funext fun q => p k _ (h q) fun y m => by simpa [ev, Subsingleton.elim q 0, Function.comp_def] using v y m⟩
  obtain ⟨r, aux_sym_2926⟩ := aux_sym_2926
  obtain ⟨B₁, s1, p1, aux_sym_1323⟩ := tow (b := N + 4 * r) s0 (by omega) (aux_lem_25990 (by omega) s0.1) aux_subset_lem_204
  have aux_sym_3055 : W ⊆ aux_sym_6407 (T.Γ a) B₁ := l'.trans (aux_lem_18765 le_rfl (aux_sym_1323.trans (aux_lem_18765 (T.anti aux_sym_5446) aux_subset_lem_204)))
  have AuxStruct291 := fun α => aux_sym_2926 α _ _ (by omega) s1 (p1.trans l) aux_sym_3055
  obtain ⟨H, h1, h2⟩ := subgroup_mem_lem_4 s.1 (p1.trans l) AuxStruct291
  obtain ⟨β, hβ⟩ := fx H ⟨r, fun h m => AuxStruct291 h (h2 h m)⟩
  obtain ⟨r', l'⟩ := T.all β
  obtain ⟨J, aux_sym_5952⟩ : ∃ J, J = N + 4 * r + 2 * r' := ⟨_, rfl⟩
  obtain ⟨B₂, s2, p2, aux_sym_1492⟩ := tow (b := J + 2 * r) s1 (by omega) (aux_lem_25990 (by omega) s1.1) aux_subset_lem_204
  have aux_sym_2416 : W ⊆ aux_sym_6407 (T.Γ a) B₂ := aux_sym_3055.trans (aux_lem_18765 le_rfl (aux_sym_1492.trans (aux_lem_18765 (T.anti (by omega)) aux_subset_lem_204)))
  have toH : ∀ r₀ ≤ r, ∀ δ ∈ T.aux_sym_5109 r₀, (∀ x ∈ B₂, δ • x ∈ aux_sym_6407 (T.Γ J) B₂) → δ ∈ H := fun r₀ e δ p q => h1 δ fun x m =>
    aux_sym_192 p (by omega) (fun x m => aux_lem_18765 (T.anti (by omega)) (p2.trans aux_subset_lem_204) (q x m)) x (aux_sym_1492 m)
  have h_step_19617 : T.Γ J ≤ H := fun γ p => toH 0 r.zero_le γ (T.aux_sym_11006 _ _ p) fun x m => ⟨γ, p, x, m, rfl⟩
  have aux_sym_2264 : T.Γ J ≤ T.Γ a ⊓ H := le_inf (T.anti (by omega)) h_step_19617
  have ref : ∀ α : G, (∀ x ∈ B₁, α • x ∈ W) → ∃ γ ∈ T.Γ a, γ * α ∈ H ∧ ∀ x ∈ B₂, (γ * α) • x ∈ aux_sym_6407 (T.Γ J) B₂ := fun α p =>
    let ⟨γ, u, v⟩ := (aux_sym_4552 (a := a) (by omega) (aux_sym_4552 (by omega) s2.1).1).2 _ r α _ s2 (AuxStruct291 α p) le_rfl fun x m =>
      aux_lem_18765 le_rfl (aux_subset_lem_204.trans aux_subset_lem_204) (aux_sym_2416 (p x (p2 m)))
    ⟨γ, u, toH _ (zero_add r).le _ (T.mul _ _ _ (T.aux_sym_11006 _ _ u) _ (AuxStruct291 α p)) v, v⟩
  obtain ⟨C₁, lo⟩ := aux_decl_171 Z (H := (T.Γ 0).comap (MulAut.conj β).toMonoidHom ⊓ H) (Y := aux_sym_6407 (T.Γ a ⊓ H) B₂) s2 (fun h m =>
    ⟨AuxStruct291 h (h2 h m.2), m.1, fun x q => by
      obtain ⟨γ, u, v, t⟩ := ref h (h2 h m.2)
      simpa [mul_smul] using aux_sym_2610 (H := T.Γ a ⊓ H) (inv_mem ⟨u, (H.mul_mem_cancel_right m.2).1 v⟩) (aux_lem_18765 aux_sym_2264 aux_subset_lem_204 (t x q))⟩)
    l' (by omega) le_rfl (aux_lem_4799 Z (aux_subset_lem_165 s2.1) (rk.mono aux_sym_2416))
  obtain ⟨C₂, up⟩ := aux_decl_293 (a := a) Z.aux_sym_6643 (by omega) (by omega) s2 h_step_19617 fun δ p => toH 0 r.zero_le δ (T.aux_sym_11006 _ _ p)
  have i0 := T.aux_sym_4077 (fun h m => AuxStruct291 h (h2 h m)) J
  have aux_sym_7635 := Subgroup.relIndex_mul_relIndex _ _ H aux_sym_2264 inf_le_right
  have aux_sym_4725 := Subgroup.relIndex_mul_relIndex _ _ H (le_inf (show _ ≤ (T.Γ 0).comap (MulAut.conj β).toMonoidHom from
    T.aux_sym_4629 r' 0 J (by omega) β l') h_step_19617) inf_le_right
  choose γ g1 g2 _ using fun i => ref (α i) fun x m => hα i x (p1 m)
  have aux_sym_5959 := card_le_lem_217 (right_ne_zero_of_mul (aux_sym_7635 ▸ i0)) _ g2 fun i j u => inj i j (by
    simpa [mul_assoc] using (T.Γ a).mul_mem ((T.Γ a).mul_mem (inv_mem (g1 i)) u.1) (g1 j))
  have aux_sym_6145 := (aux_lem_5392 (K := (T.Γ 0).comap (MulAut.conj β).toMonoidHom) (S.image fun t => β⁻¹ * t * β) fun h m =>
    let ⟨t, u, v⟩ := hS _ (hβ h m); ⟨_, Finset.mem_image_of_mem _ u, by simpa [mul_assoc] using v⟩).2.trans Finset.card_image_le
  rw [Subgroup.inf_relIndex_right] at aux_sym_4725
  have d0 := Nat.div_pos ge S0
  have d1 := Nat.lt_mul_div_succ (Fintype.card τ) S0
  have d2 := Nat.mul_div_le (Fintype.card τ) S.card
  generalize Fintype.card τ / S.card = d at *
  refine ⟨d, C₁ + C₂, by nlinarith, fun k => by_contra fun n => ?_⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.mul_pos d0 (Nat.choose_pos (Nat.le_add_left e k))).ne'
  rw [hm, ← aux_sym_85, ← add_assoc, mul_add, mul_add] at n
  have aux_sym_8537 := aux_le_lem_4908 (lo k) (up _ m (aux_lem_29511 n le_rfl (p2.trans (p1.trans l))))
  have aux_sym_9517 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (aux_sym_7635 ▸ i0))
  generalize (k + e).choose e = ch at *
  refine lt_irrefl _ (calc
    _ < (T.Γ J).relIndex (T.Γ a ⊓ H) * (m + 1) * S.card := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left m.lt_succ_self aux_sym_9517) S0
    _ = (T.Γ J).relIndex (T.Γ a ⊓ H) * (S.card * d) * ch := by rw [← hm]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (((Nat.mul_le_mul_left _ (d2.trans aux_sym_5959)).trans_eq (aux_sym_7635.trans aux_sym_4725.symm)).trans (Nat.mul_le_mul_left _ aux_sym_6145))
    _ ≤ _ := by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ aux_sym_8537)
theorem aux_sym_5190 {Y : Set A} {δ n : ℕ} {x : A} (c : T.aux_sym_995 a Y) (s' : T.aux_sym_8288 N B) (m' : x ∈ B) (aux_sym_5446 : a + 2 * r ≤ N) (rk : aux_sym_9784 z B (e + 1))
    (gp : ∀ (R : Finset (Set A)) (d C : Set A → ℕ), (∀ i ∈ R, (T.aux_sym_3558 a i = e ∧ Maximal (fun W => T.aux_sym_8288 a W ∧ W ⊆ Y) i) ∧
      ∀ k, aux_sym_1561 (T.F a (w * (k + C i))) i (d i * (k + e).choose e)) → ∑ i ∈ R, d i ≤ δ)
    (aux_sym_2926 : ∀ (α : G) W, T.aux_sym_8288 a W → α • x ∈ W → W ⊆ Y → aux_sym_5701 T a W ∧ ¬ aux_sym_9784 z W (e + 2)) (α : Fin n → G)
    (hα : ∀ j, α j ∈ T.aux_sym_5109 r ∧ ∀ x ∈ B, α j • x ∈ Y) (inj : ∀ j j', α j * (α j')⁻¹ ∈ T.Γ 0 → j = j') : n ≤ 2 * S.card * δ := by
  classical
  choose C c1 c2 using fun j => comp c (hα j).1 aux_sym_5446 s' (hα j).2
  have aux_sym_10146 := fun j => aux_sym_2926 _ _ (c1 j).1.1 (c2 j _ m') (c1 j).1.2
  have aux_sym_10046 : ∀ j, C j ⊆ aux_sym_6407 (T.Γ a) {x | (α j)⁻¹ • x ∈ B} ∧ T.aux_sym_3558 a (C j) = e := fun j => by
    have o := aux_mem_lem_448 s' (hα j).1 aux_sym_5446
    obtain ⟨I, p⟩ := aux_lem_6940 Z s' (hα j).1 (by omega) rk
    have u := (aux_iff_lem_1833 Z o).2 ⟨I, of_complex_lem_808 p fun x q => ⟨α j • x, aux_subset_lem_204 (by simpa using q), (T.J (α j) x ^ w)⁻¹,
      funext fun _ => div_eq_inv_mul _ _⟩⟩
    have t : T.aux_sym_3558 a (C j) ≤ e := not_lt.1 fun q => (aux_sym_10146 j).2 ((aux_iff_lem_1833 Z (c1 j).1.1).1 q)
    have l : aux_sym_6407 (T.Γ a) {x | (α j)⁻¹ • x ∈ B} ⊆ C j :=
      Set.Subset.trans (aux_lem_18765 le_rfl fun x q => aux_subset_lem_204 (by simpa using c2 j _ q)) (aux_subset_lem_97 (c1 j).1.1.1)
    have : aux_sym_6407 (T.Γ a) {x | (α j)⁻¹ • x ∈ B} = C j := by_contra fun q =>
      (((T.n1 _ _ _ (T.aux_sym_6806 _ _ _ _ _ (T.aux_sym_5355 _).aux_sym_5355.1).1).2.2.2.2 _ o).2 _ (c1 j).1.1 (l.ssubset_of_ne q)).not_ge (t.trans u)
    exact ⟨this.ge, t.antisymm (this ▸ u)⟩
  choose! D K aux_sym_5336 aux_sym_5555 using fun R (q : R ∈ Finset.univ.image C) => show ∃ D K, Fintype.card {j // C j = R} ≤ 2 * S.card * D ∧
      ∀ k, aux_sym_1561 (T.F a (w * (k + K))) R (D * (k + e).choose e) by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 q
    obtain ⟨B₀, t1, t2, aux_sym_9222⟩ := tow (c1 j).1.1 (by omega) (aux_sym_10945 (T.inv _ _ (hα j).1) le_rfl s'.1) (aux_sym_10046 j).1
    exact aux_sym_204 Z fx hS (c1 j).1.1 t1 (by omega) (fun x u => by simpa using c2 j _ (t2 u)) aux_sym_9222 (aux_sym_10146 j).1
      (fun j' : {j' // C j' = C j} => α j' * (α j)⁻¹) (fun j' x u => j'.2.subset (mul_smul (α j') _ x ▸ c2 j' _ (t2 u)))
      (fun _ _ u => Subtype.ext (inj _ _ (T.anti (Nat.zero_le _) (by simpa [mul_assoc] using u)))) ((aux_iff_lem_1833 Z (c1 j).1.1).1 (aux_sym_10046 j).2.ge)
  calc n = _ := (Finset.card_fin n).symm.trans (Finset.card_eq_sum_card_image C _)
    _ ≤ ∑ R ∈ Finset.univ.image C, 2 * S.card * D R := Finset.sum_le_sum fun R q => (Fintype.card_subtype _).ge.trans (aux_sym_5336 R q)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine Nat.mul_le_mul_left _ (gp _ D K fun R q => ⟨?_, aux_sym_5555 _ q⟩)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 q
      exact ⟨(aux_sym_10046 j).2, c1 j⟩
theorem card_le_of_subgroup_complex_lem (aux_sym_490 : auxDef_8517) {d v : ℕ} {Δ ℓ : ℕ → ℕ} {U : ℕ → Subgroup G} {f : A → ℂ} {y : A}
    (gp : ∀ a (R : Finset (Set A)) (d C : Set A → ℕ) Y e δ, (∀ i ∈ R, T.aux_sym_8288 a i ∧ i ⊆ Y ∧ (∀ j ∈ R, i ⊆ j → i = j) ∧
      ∀ k, aux_sym_1561 (T.F a (w * (k + C i))) i (d i * (k + e).choose e)) → aux_sym_235 (T.F a) Y e δ → ∑ i ∈ R, d i ≤ e.factorial * (2 * w + 1) ^ e * δ)
    (top : ∀ a, T.aux_sym_8288 a T.Ω ∧ T.aux_sym_3558 a T.Ω = d ∧ aux_sym_235 (T.F a) T.Ω d (Δ a)) (aux_sym_1403 : Monotone U) (ln : ∀ i, ∀ α ∈ U i, α ∈ T.aux_sym_5109 (ℓ i))
    (hf : f ∈ T.F 0 v) (v0 : 0 < v) (aux_sym_1305 : ∃ x ∈ T.Ω, f x ≠ 0) (hy : y ∈ T.Ω) (aux_sym_7754 : ∀ α ∈ U (d + 1), f (α • y) = 0)
    (aux_sym_2926 : ∀ (α : G) a W, T.aux_sym_8288 a W → α • y ∈ W → W ≠ T.Ω → aux_sym_5701 T a W) : ∃ i ≤ d, ∀ n (α : Fin n → G), (∀ j, α j ∈ U (i + 1)) →
      (∀ j j', α j * (α j')⁻¹ ∈ T.Γ 0 → j = j') →
      n ≤ 2 * S.card * (d.factorial * (2 * w + 1) ^ d * (Δ (2 * ℓ i) * (v * w + 1) ^ d ^ 2)) := by
  obtain ⟨aux_sym_4529, aux_sym_5944⟩ : ∃ aux_sym_4529 : ℕ → Set A, ∀ i, aux_sym_4529 i = {x ∈ T.Ω | ∀ g ∈ (T.aux_sym_120 · v f) '' U i, g x = 0} := ⟨_, fun _ => rfl⟩
  have aux_sym_7081 : ∀ i x, x ∈ aux_sym_4529 i ↔ x ∈ T.Ω ∧ ∀ α ∈ U i, f (α • x) = 0 := fun i x => by
    rw [aux_sym_5944]; exact and_congr_right fun m => Set.forall_mem_image.trans (forall₂_congr fun _ _ => aux_lem_18539 m)
  have tm : ∀ i, (T.aux_sym_120 · v f) '' U i ⊆ T.F (2 * ℓ i) v := by rintro i _ ⟨α, p, rfl⟩; exact aux_sym_1349 (ln i α p) (by omega) hf
  have zc : ∀ i, T.aux_sym_995 (2 * ℓ i) (aux_sym_4529 i) := fun i => aux_sym_9434.2 ⟨fun x m => ((aux_sym_7081 i x).1 m).1, fun x m n => by_contra fun c =>
    n ((aux_sym_5944 i).superset ⟨m, fun g p => by_contra fun q => c ⟨v, g, tm i p, fun x u => ((aux_sym_5944 i).subset u).2 g p, q⟩⟩)⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ → Prop, ∀ i e, P i e ↔ ∃ (α : G) (N : ℕ) (W : Set A), T.aux_sym_8288 N W ∧ α • y ∈ W ∧ W ⊆ aux_sym_4529 i ∧ aux_sym_9784 z W (e + 1) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have aux_sym_7311 : ∀ i e, P i e → e ≤ d := fun i e p => let ⟨_, _, _, s, _, _, rk⟩ := (hP _ _).1 p
    ((aux_iff_lem_1833 Z (top 0).1).2 (rk.mono (aux_subset_lem_165 s.1))).trans_eq (top 0).2.1
  obtain ⟨i, id, e, p1, p2⟩ : ∃ i ≤ d, ∃ e, P (i + 1) e ∧ ¬ P i (e + 1) := by_contra fun c => by
    push Not at c
    have : ∀ j i, i + j = d + 1 → P i j := fun j => by
      induction j with
      | zero =>
        rintro i (rfl : i = _)
        obtain ⟨C, u, t⟩ := ((T.n1 _ _ _ (T.aux_sym_6806 _ _ _ _ _ (T.aux_sym_5355 _).aux_sym_5355.1).1).2.1 _ (zc _)).2.subset ((aux_sym_7081 _ y).2 ⟨hy, aux_sym_7754⟩)
        exact (hP _ _).2 ⟨1, _, C, u.1.1, by rwa [one_smul], u.1.2, (aux_iff_lem_1833 Z u.1.1).1 (Nat.zero_le _)⟩
      | succ j ih => exact fun i u => c i (by omega) j (ih _ (by omega))
    exact absurd (aux_sym_7311 _ _ (this _ 0 (zero_add _))) (by omega)
  obtain ⟨β, N, W, s, m, l, rk⟩ := (hP _ _).1 p1
  obtain ⟨B, s', m', l1, aux_sym_1247⟩ := aux_mem_lem_2362 (b := N + 2 * ℓ i + 2 * ℓ (i + 1)) s (by omega) m
  obtain ⟨t1, t2, aux_sym_9222⟩ := top (2 * ℓ i)
  have aux_sym_8407 := aux_sym_490 _ _ _ _ _ _ _ (T.aux_sym_5355 (2 * ℓ i)) _ _ v w (Δ (2 * ℓ i)) e t1 (by rwa [← t2] at aux_sym_9222) (tm i) v0 Z.aux_sym_6643
    fun x q => let ⟨j, u⟩ := Z.ne x q; ⟨_, aux_sym_1966 (Nat.zero_le _) (Z.aux_sym_4243 j), u⟩
  rw [← aux_sym_5944, show dim _ _ T.Ω = d from t2] at aux_sym_8407
  refine ⟨i, id, fun n α hα => aux_sym_5190 Z fx hS (zc i) s' m' (r := ℓ (i + 1)) (by omega) (aux_lem_4799 Z (aux_subset_lem_165 s'.1) (rk.mono aux_sym_1247))
    (fun R D K h => (gp _ R D K _ e _ (fun C q => ⟨(h C q).1.2.1.1, Set.subset_sUnion_of_mem (h C q).1, fun C' q' =>
      (h C q).1.2.eq_of_le (h C' q').1.2.1, (h C q).2⟩) aux_sym_8407).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.factorial_le (aux_sym_7311 _ _ p1)) (Nat.pow_le_pow_right (by omega) (aux_sym_7311 _ _ p1))))) (fun γ C u q t => ?_) α fun j =>
    ⟨ln _ _ (hα j), fun x q => (aux_sym_7081 i _).2 ⟨T.mem _ _ (aux_subset_lem_165 s'.1 q), fun γ u => ?_⟩⟩⟩
  · rw [← mul_smul] at q
    refine ⟨aux_sym_2926 _ _ _ u q ?_, fun k => p2 ((hP _ _).2 ⟨_, _, C, u, q, t, k⟩)⟩
    rintro rfl
    obtain ⟨x, x1, aux_sym_9368⟩ := aux_sym_1305
    exact aux_sym_9368 (by simpa using ((aux_sym_7081 i x).1 (t x1)).2 1 (one_mem _))
  · rw [← mul_smul]; exact ((aux_sym_7081 _ x).1 (l (l1 q))).2 _ (mul_mem (aux_sym_1403 i.le_succ u) (hα j))
end aux_sym_6671.aux_sym_2639.AuxNs1699
