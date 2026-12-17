module

public import Proofs.Finset.SubmonoidFinsetSum2

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.aux_sym_340
variable {A B : Type}

def Loc (e e' : aux_sym_340 A) : Prop :=
  ∃ K ∈ submonoidDef_5 e.X e'.X e.d e'.d, (∀ ω x, e.T ω x = ∑ x', K x x' * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → K x x' ≠ 0 → e.aux_decl_350 x ≤ e'.aux_decl_350 x'

def AuxStruct3 (e : aux_sym_340 A) (e' : aux_sym_340 B) : Prop := ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l

theorem aux_iff_lem_844 {e e' : aux_sym_340 A} : e.AuxNs57 e' ↔ e.AuxStruct3 e' ∧ e.Loc e' :=
  and_congr Iff.rfl (sum_prod_iff_lem e.T e'.T fun x x' => e.aux_decl_350 x ≤ e'.aux_decl_350 x')

theorem Loc.aux_sym_4418 {e e' : aux_sym_340 A} (h : e.Loc e') (h' : e.AuxStruct3 e') : e.aux_sym_7606 e' :=
  .single (aux_iff_lem_844.2 ⟨h', h⟩)

theorem Loc.aux_lem_25595 {e e' : aux_sym_340 A} (ψ : (∀ l, e.X l) → ∀ l, e'.X l)
    (hψ : ∀ l' x₁ x₂, (∀ l, e.d l = e'.d l' → x₁ l = x₂ l) → ψ x₁ l' = ψ x₂ l')
    (f : (∀ l, e.X l) → ℚ) (hf : (fun x _ => f x) ∈ submonoidDef_5 e.X e'.X e.d e'.d)
    (hT : ∀ ω x, e.T ω x = f x * e'.T ω (ψ x))
    (hw : ∀ ω x, e.T ω x ≠ 0 → e.aux_decl_350 x ≤ e'.aux_decl_350 (ψ x)) : e.Loc e' := by
  have hc : (fun x x' => aux_sym_4076 (x' = ψ x)) ∈ submonoidDef_5 e.X e'.X e.d e'.d :=
    aux_mem_lem_2255 e'.d (fun l x x' => x' l = ψ x l)
      (fun l _ _ _ _ h h' => by dsimp only; rw [h' l rfl, hψ l _ _ h]) fun _ _ => funext_iff
  refine ⟨_, aux_mem_lem_371 hf hc, fun ω x => ?_, fun ω x x' _ hK => ?_⟩
  · rw [hT, ← sum_eq_lem_27 (ψ x) fun x' => f x * e'.T ω x']
    exact sum_congr rfl fun _ _ => by ring
  · obtain rfl := aux_iff_lem_373.1 (right_ne_zero_of_mul hK)
    exact hw ω x (hT ω x ▸ mul_ne_zero (left_ne_zero_of_mul hK) ‹_›)

theorem Loc.aux_lem_191 {e e' : aux_sym_340 A} {P : A → Type} [∀ ω, Fintype (P ω)]
    (n : ∀ ω, P ω → ∀ l, e'.X l) (c : ∀ ω, P ω → ℚ)
    (hT' : ∀ ω x', e'.T ω x' = ∑ p, aux_sym_4076 (x' = n ω p) * c ω p)
    {K : (∀ l, e.X l) → (∀ l, e'.X l) → ℚ} (hK : K ∈ submonoidDef_5 e.X e'.X e.d e'.d)
    (hT : ∀ ω x, e.T ω x = ∑ p, K x (n ω p) * c ω p)
    (hw : ∀ ω x p, c ω p ≠ 0 → K x (n ω p) ≠ 0 → e.aux_decl_350 x ≤ e'.aux_decl_350 (n ω p)) : e.Loc e' := by
  refine ⟨K, hK, fun ω x => ?_, fun ω x x' h0 hK0 => ?_⟩
  · simp_rw [hT, hT', mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_eq_lem_27 (n ω p) fun x' => K x x' * c ω p]
    exact sum_congr rfl fun _ _ => by ring
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hT' ω x' ▸ h0)
    obtain rfl := aux_iff_lem_373.1 (left_ne_zero_of_mul hp)
    exact hw ω x p (right_ne_zero_of_mul hp) hK0

theorem Loc.aux_sym_169 (e : aux_sym_340 A) : e.Loc e :=
  Loc.aux_lem_25595 id (fun l' _ _ h => h l' rfl) (fun _ => 1) (aux_mem_lem_1741 1)
    (fun _ _ => (one_mul _).symm) fun _ _ _ => le_rfl

theorem AuxStruct3.aux_sym_169 (e : aux_sym_340 A) : e.AuxStruct3 e := fun l => .inr ⟨l, rfl⟩

theorem AuxNs57.aux_sym_169 (e : aux_sym_340 A) : e.AuxNs57 e := aux_iff_lem_844.2 ⟨AuxStruct3.aux_sym_169 e, Loc.aux_sym_169 e⟩

def aux_sym_378 (e : aux_sym_340 A) [Fintype A] (q : B → A → ℚ) : aux_sym_340 B :=
  { e with T := fun β x => ∑ α, q β α * e.T α x }

theorem Loc.aux_sym_378 [Fintype A] {e e' : aux_sym_340 A} (h : e.Loc e') (q : B → A → ℚ) :
    (e.aux_sym_378 q).Loc (e'.aux_sym_378 q) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  refine ⟨K, hK, fun β (x : ∀ l, e.X l) => ?_, fun β x x' h0 hK0 => ?_⟩
  · show ∑ α, q β α * e.T α x = ∑ x', K x x' * ∑ α, q β α * e'.T α x'
    simp_rw [hT, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero h0
    exact hw α x x' (right_ne_zero_of_mul hα) hK0

theorem Loc.aux_sym_254 {e e' : aux_sym_340 A} (h : e.Loc e') (f : B → A) : (e.aux_sym_254 f).Loc (e'.aux_sym_254 f) :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, fun b => hT (f b), fun b => hw (f b)⟩

theorem aux_eq_lem_4311 (e : aux_sym_340 A) (c : ℝ) (x) : (e.up c).aux_decl_350 x = e.aux_decl_350 x + c :=
  (add_assoc _ _ _).symm

theorem Loc.up {e e' : aux_sym_340 A} (h : e.Loc e') {c c' : ℝ} (hc : c ≤ c') :
    (e.up c).Loc (e'.up c') :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, hT, fun ω x x' h0 hK0 => by
    rw [aux_eq_lem_4311, aux_eq_lem_4311]; exact add_le_add (hw ω x x' h0 hK0) hc⟩

theorem Loc.aux_sym_159 {e e' : aux_sym_340 A} (h : e.Loc e') : e.aux_sym_159.Loc e'.aux_sym_159 :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, aux_mem_lem_2655 hK aux_sym_4445 id id (fun v _ _ h => h v rfl) fun v _ _ h => h v rfl, hT, hw⟩

theorem aux_eq_lem_1246 (e : aux_sym_340 A) (t : ℝ) (x : ∀ l, e.X l) : (e.aux_sym_226 t).aux_decl_350 x = t * e.aux_decl_350 x := by
  change ∑ l, t * e.wt l (x l) + t * e.aux_sym_6643 = _
  rw [aux_decl_350, mul_add, mul_sum]

theorem Loc.aux_sym_226 {e e' : aux_sym_340 A} (h : e.Loc e') {t : ℝ} (ht : 0 ≤ t) :
    (e.aux_sym_226 t).Loc (e'.aux_sym_226 t) :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, aux_mem_lem_2655 hK (t • ·) id id (fun v _ _ h => h v rfl) (fun v _ _ h => h v rfl), hT,
    fun ω x x' h0 hK0 => by
      exact (aux_eq_lem_1246 e t x).trans_le <|
        (mul_le_mul_of_nonneg_left (hw ω x x' h0 hK0) ht).trans_eq (aux_eq_lem_1246 e' t x').symm⟩

theorem aux_eq_lem_16271 (e : aux_sym_340 A) (f : aux_sym_340 B) (x) :
    (e.mul f).aux_decl_350 x = e.aux_decl_350 (fun l => x (.inl l)) + f.aux_decl_350 fun l => x (.inr l) := by
  change ∑ l : e.L ⊕ f.L, _ + (e.aux_sym_6643 + f.aux_sym_6643) = _
  rw [Fintype.sum_sum_type]
  exact add_add_add_comm _ _ _ _

theorem sum_eq_lem_922 {L L' : Type} {X : L ⊕ L' → Type} {_ : Fintype (∀ l, X l)}
    {_ : Fintype (∀ l, X (.inl l))} {_ : Fintype (∀ l, X (.inr l))}
    (f : (∀ l, X (.inl l)) → ℚ) (g : (∀ l, X (.inr l)) → ℚ) :
    ∑ x : ∀ l, X l, f (fun l => x (.inl l)) * g (fun l => x (.inr l)) = (∑ x, f x) * ∑ x, g x := by
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumPiEquivProdPi X) _ _ fun _ => rfl

theorem Loc.mul {e e' : aux_sym_340 A} {f f' : aux_sym_340 B} (h : e.Loc e') (h' : f.Loc f') :
    (e.mul f).Loc (e'.mul f') := by
  obtain ⟨K, hK, hT, hw⟩ := h
  obtain ⟨K', hK', hT', hw'⟩ := h'
  refine ⟨_, aux_mem_lem_371 (aux_mem_lem_2655 hK id (fun (x : ∀ v, (e.mul f).X v) l => x (Sum.inl l))
      (fun (x : ∀ v, (e'.mul f').X v) l => x (Sum.inl l)) (fun v _ _ h => h (Sum.inl v) rfl)
      fun v _ _ h => h (Sum.inl v) rfl) (aux_mem_lem_2655 hK' id
      (fun (x : ∀ v, (e.mul f).X v) l => x (Sum.inr l))
      (fun (x : ∀ v, (e'.mul f').X v) l => x (Sum.inr l))
      (fun v _ _ h => h (Sum.inr v) rfl) fun v _ _ h => h (Sum.inr v) rfl),
    fun ω x => ?_, fun ω x x' h0 hK0 => ?_⟩
  · refine (congrArg₂ (· * ·) (hT ω.1 _) (hT' ω.2 _)).trans ?_
    refine (sum_eq_lem_922 (X := (e'.mul f').X) _ _).symm.trans (sum_congr rfl fun _ _ => ?_)
    change _ = _ * (_ * _); ring
  · refine (aux_eq_lem_16271 e f x).trans_le (le_of_le_of_eq ?_ (aux_eq_lem_16271 e' f' x').symm)
    exact add_le_add (hw _ _ _ (left_ne_zero_of_mul h0) (left_ne_zero_of_mul hK0))
      (hw' _ _ _ (right_ne_zero_of_mul h0) (right_ne_zero_of_mul hK0))

theorem sum_eq_lem_795 {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, aux_sym_340 (A p)) (x) :
    (aux_decl_151 e).aux_decl_350 x = ∑ p, (e p).aux_decl_350 fun l => x ⟨p, l⟩ := by
  change ∑ l : (p : P) × (e p).L, _ + ∑ p, (e p).aux_sym_6643 = _
  rw [Fintype.sum_sigma, ← sum_add_distrib]
  rfl

theorem AuxStruct3.mul {A' B' : Type} {e : aux_sym_340 A} {e' : aux_sym_340 A'} {f : aux_sym_340 B} {f' : aux_sym_340 B'}
    (h : e.AuxStruct3 e') (h' : f.AuxStruct3 f') : (e.mul f).AuxStruct3 (e'.mul f') := fun
  | .inl l => (h l).imp_right fun ⟨l', hl⟩ => ⟨.inl l', hl⟩
  | .inr l => (h' l).imp_right fun ⟨l', hl⟩ => ⟨.inr l', hl⟩

theorem aux_eq_zero_lem_942 : aux_sym_4445 0 = 0 := by
  ext i; fin_cases i <;> simp [aux_sym_4445]

theorem aux_eq_lem_5539 (p : AuxNs119) : aux_sym_4445 (aux_sym_4445 p) = p := by
  ext i; fin_cases i <;> simp [aux_sym_4445]

theorem aux_eq_lem_236 (e : aux_sym_340 A) : e.aux_sym_159.aux_sym_159 = e := by
  simp [aux_sym_159, aux_eq_lem_5539]

theorem aux_sym_7606.lift {e e' : aux_sym_340 A} (h : e.aux_sym_7606 e') (Φ : aux_sym_340 A → aux_sym_340 B)
    (hΦ : ∀ e e', e.AuxStruct3 e' → e.Loc e' → (Φ e).AuxStruct3 (Φ e') ∧ (Φ e).Loc (Φ e')) :
    (Φ e).aux_sym_7606 (Φ e') := by
  unfold aux_sym_7606 at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (aux_iff_lem_844.2 ((aux_iff_lem_844.1 hs).elim (hΦ _ _)))

end aux_sym_4249.AuxNs65.aux_sym_340
