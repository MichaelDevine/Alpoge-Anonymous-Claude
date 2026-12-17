module

public import Proofs.Finset.FinsetOptionSum3

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] (F : Flat)

theorem aux_sym_10314.aux_eq_lem_4311 (a : aux_sym_10314) (c : ℝ) (x) : (a.up c).aux_decl_350 x = a.aux_decl_350 x + c := by
  exact (add_assoc _ _ _).symm

theorem aux_sym_10314.aux_sym_7606.up {a b : aux_sym_10314} (h : a.aux_sym_7606 b) (c : ℝ) : (a.up c).aux_sym_7606 (b.up c) :=
  Relation.ReflTransGen.lift (fun a : aux_sym_10314 => a.up c)
    (fun _ _ ⟨S, hT, hw⟩ => ⟨S, hT, fun x x' h0 hz => by
      rw [aux_sym_10314.aux_eq_lem_4311, aux_sym_10314.aux_eq_lem_4311]; linarith [hw x x' h0 hz]⟩) _ _ h

theorem aux_sym_10314.aux_eq_lem_5345 (G : ℝ) (a : aux_sym_10314) (wt : ∀ v, a.X v → ℝ) (aux_sym_6643 : ℝ)
    (h : ∀ x, (a.aux_sym_5931 a.y wt aux_sym_6643).aux_decl_350 x = a.aux_decl_350 x) : (a.aux_sym_5931 a.y wt aux_sym_6643).ex F G = a.ex F G :=
  aux_eq_lem_6537 F G
    (aux_sym_7606.of_prod_lem id (fun _ => rfl) (fun _ _ => 1) (fun _ x => x) (fun _ => by simp [aux_sym_5931])
      fun x _ => (h x).le)
    (aux_sym_7606.of_prod_lem id (fun _ => rfl) (fun _ _ => 1) (fun _ x => x) (fun _ => by simp [aux_sym_5931])
      fun x _ => (h x).ge)

theorem aux_sym_10314.aux_eq_lem_3481 (G : ℝ) (a : aux_sym_10314) (c : AuxNs119) : (a.shift c).ex F G = a.ex F G := by
  show (if a.T = 0 then _ else _) = _; unfold ex; split_ifs with h; rfl; rw [aux_eq_lem_397 F a h]

theorem aux_sym_10314.aux_eq_lem_2750 {F F' : Flat} (h : AuxNs563 F F') (G : ℝ) (a : aux_sym_10314) :
    a.ex F' G = a.aux_sym_159.ex F G := by
  unfold ex; show _ = if a.T = 0 then _ else _; split_ifs; rfl; rw [aux_eq_lem_4647 h a]

theorem aux_sym_10314.aux_eq_zero_lem_130 (G : ℝ) {a : aux_sym_10314} (h : a.T = 0) : a.ex F G = 0 :=
  aux_eq_zero_lem_2009 F G h

def aux_sym_340.shift (e : aux_sym_340 A) (p : AuxNs119) : aux_sym_340 A := { e with d := fun l => e.d l + p }

omit [Fintype A] in
theorem aux_sym_340.Loc.shift {e e' : aux_sym_340 A} (h : e.Loc e') (p : AuxNs119) : (e.shift p).Loc (e'.shift p) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  exact ⟨K, aux_mem_lem_2655 hK (· + p) id id (fun v _ _ h => h v rfl) (fun v _ _ h => h v rfl), hT, hw⟩

theorem aux_eq_lem_432 (s : ℝ) (t : aux_sym_340 B) (u : aux_sym_340 A) (k : B → A → ℚ) (z) :
    (aux_sym_307 s t u k).aux_decl_350 z = t.aux_decl_350 (fun l => z (.inl l)) + u.aux_decl_350 fun l => z (.inr l) :=
  aux_sym_340.aux_eq_lem_16271 t u z

private theorem aux_lem_6977 (s : ℝ) (t : aux_sym_340 B) (u : aux_sym_340 A) (k : B → A → ℚ) (z) :
    (aux_sym_307 s t u k).T z =
      (((t.shift !₂[0, s]).mul u).aux_sym_378 fun _ : Unit => Function.uncurry k).T () z := by
  simp only [aux_sym_307, aux_sym_340.aux_sym_378, aux_sym_340.mul, aux_sym_340.shift, Fintype.sum_prod_type, Function.uncurry_apply_pair,
    mul_assoc]

theorem aux_lem_33094 {s : ℝ} {t t' : aux_sym_340 B} {u u' : aux_sym_340 A} (h : t.Loc t') (h' : u.Loc u')
    (k : B → A → ℚ) : (aux_sym_307 s t u k).AuxNs57 (aux_sym_307 s t' u' k) := by
  obtain ⟨K, hK, hT, hw⟩ := ((h.shift !₂[0, s]).mul h').aux_sym_378 fun _ : Unit => Function.uncurry k
  exact aux_sym_10314.of_sum_lem_4 hK (fun x => by simp only [aux_lem_6977]; exact hT () x)
    fun x x' h0 => hw () x x' (by simpa only [aux_lem_6977] using h0)

theorem aux_lem_6026 {s : ℝ} {t t' : aux_sym_340 B} {u u' : aux_sym_340 A} (h : t.aux_sym_7606 t') (h' : u.aux_sym_7606 u')
    (k : B → A → ℚ) : (aux_sym_307 s t u k).aux_sym_7606 (aux_sym_307 s t' u' k) :=
  (Relation.ReflTransGen.lift (aux_sym_307 s · u k)
    (fun _ _ hs => aux_lem_33094 (aux_sym_340.aux_iff_lem_844.1 hs).2 (.aux_sym_169 u) k) _ _ h).trans
  (Relation.ReflTransGen.lift (aux_sym_307 s t' · k)
    (fun _ _ hs => aux_lem_33094 (.aux_sym_169 t') (aux_sym_340.aux_iff_lem_844.1 hs).2 k) _ _ h')

theorem eq_of_sum_lem_22 (s : ℝ) (t : aux_sym_340 B) (u : aux_sym_340 A) (φ : B' → B) (ψ : A' → A)
    {k' : B' → A' → ℚ} {k : B → A → ℚ}
    (h : ∀ f : B → A → ℚ, ∑ β, ∑ α, k' β α * f (φ β) (ψ α) = ∑ β, ∑ α, k β α * f β α) :
    aux_sym_307 s (t.aux_sym_254 φ) (u.aux_sym_254 ψ) k' = aux_sym_307 s t u k := by
  show (aux_sym_307 s t u k).auxDef_7188 _ = (aux_sym_307 s t u k).auxDef_7188 (aux_sym_307 s t u k).T
  congr 1; funext z
  simpa only [aux_sym_307, aux_sym_340.aux_sym_254, mul_assoc] using
    h fun β α => t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)

theorem aux_eq_lem_10603 (s : ℝ) (t : aux_sym_340 B) (u : aux_sym_340 A) (k : B → A → ℚ) :
    aux_sym_307 s t u k = aux_sym_307 s t (u.aux_sym_378 k) fun β β' => aux_sym_4076 (β = β') := by
  show (aux_sym_307 s t u k).auxDef_7188 (aux_sym_307 s t u k).T = (aux_sym_307 s t u k).auxDef_7188 _
  congr 1; funext z
  simp only [aux_sym_307, aux_sym_340.aux_sym_378, mul_assoc, sum_eq_lem_849]
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem aux_lem_7561 {s : ℝ} (t : aux_sym_340 B) {u : aux_sym_340 A} {u' : aux_sym_340 A'} {k : B → A → ℚ}
    {k' : B → A' → ℚ} (h : (u.aux_sym_378 k).Loc (u'.aux_sym_378 k')) : (aux_sym_307 s t u k).AuxNs57 (aux_sym_307 s t u' k') := by
  rw [aux_eq_lem_10603 s t u k, aux_eq_lem_10603 s t u' k']; exact aux_lem_33094 (.aux_sym_169 t) h _

theorem aux_eq_lem_6483 (s : ℝ) (t : aux_sym_340 B) (u : aux_sym_340 A) (k : B → A → ℚ) (c c' : ℝ) :
    aux_sym_307 s (t.up c) (u.up c') k = (aux_sym_307 s t u k).up (c + c') := by
  simp only [aux_sym_307, aux_sym_340.up, aux_sym_10314.up]; congr 1; ring

theorem aux_lem_1863 (s : ℝ) (t : aux_sym_340 B) (u : aux_sym_340 A) (c : ℚ) (k : B → A → ℚ) :
    (aux_sym_307 s t u fun β α => c * k β α).aux_sym_7606 (aux_sym_307 s t u k) :=
  aux_sym_10314.AuxNs57.aux_sym_4418 <| aux_lem_7561 t <| aux_sym_340.Loc.aux_lem_25595 id (fun l _ _ hx => hx l rfl) (fun _ => c)
    (aux_mem_lem_1741 c) (fun _ _ => by simp only [aux_sym_340.aux_sym_378, Finset.mul_sum, mul_assoc, id])
    fun _ _ _ => le_rfl

private theorem aux_lem_7724 (s : ℝ) (t : aux_sym_340 B) (u : aux_sym_340 A) (k : B → A → ℚ) (p q : AuxNs119)
    (h : !₂[0, s] + p = q) (h' : p = !₂[0, -s] + q) :
    ((aux_sym_307 s t u k).shift p).aux_sym_7606 ((aux_sym_307 (-s) u t fun α β => k β α).shift q) := by
  refine aux_sym_10314.aux_sym_7606.of_prod_lem Sum.swap (fun v => ?_) (fun _ _ => 1)
    (fun | .inl _, x => x | .inr _, x => x) (fun z => ?_) fun z _ => ?_
  · rcases v with l | l
    · simp [aux_sym_10314.shift, aux_sym_10314.aux_sym_5931, aux_sym_307, h', add_assoc]
    · simp [aux_sym_10314.shift, aux_sym_10314.aux_sym_5931, aux_sym_307, ← h, add_assoc]
  · rw [prod_const_one, one_mul]; dsimp only [aux_sym_10314.shift, aux_sym_10314.aux_sym_5931, aux_sym_307, Sum.swap_inl, Sum.swap_inr]
    rw [Finset.sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · refine le_of_eq (Eq.trans ?_ (aux_eq_lem_432 (-s) u t (fun α β => k β α) _).symm)
    exact (aux_eq_lem_432 s t u k z).trans (add_comm _ _)

theorem aux_eq_lem_13785 (G s : ℝ) (t : aux_sym_340 B) (u : aux_sym_340 A) (k : B → A → ℚ) :
    (aux_sym_307 s t u k).ex F G = (aux_sym_307 (-s) u t fun α β => k β α).ex F G := by
  have h₁ := aux_lem_7724 s t u k 0 !₂[0, s] (by simp) (by ext i; fin_cases i <;> simp)
  have h₂ := aux_lem_7724 (-s) u t (fun α β => k β α) !₂[0, s] 0
    (by ext i; fin_cases i <;> simp) (by simp)
  rw [neg_neg] at h₂
  rw [← aux_sym_10314.aux_eq_lem_3481 F G (aux_sym_307 s t u k) 0,
    ← aux_sym_10314.aux_eq_lem_3481 F G (aux_sym_307 (-s) u t fun α β => k β α) !₂[0, s]]
  exact aux_sym_10314.aux_eq_lem_6537 F G h₁ h₂

theorem aux_eq_lem_10129 (s : ℝ) (t : aux_sym_340 B) (u : aux_sym_340 A) (k : B → A → ℚ) :
    (aux_sym_307 s t u k).aux_sym_159 = aux_sym_307 (-s) t.aux_sym_159 u.aux_sym_159 k := by
  simp only [aux_sym_10314.aux_sym_159, aux_sym_10314.aux_sym_5931, aux_sym_307, aux_sym_340.aux_sym_159]; congr 1; funext v
  rcases v with l | l <;> simp [aux_sym_4445]
  ext i; fin_cases i <;> simp [add_comm]

end aux_sym_4249.AuxNs65
