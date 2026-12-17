module

public import Proofs.Finset.FinsetOptionSum

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] (F : Flat)

theorem aux_sym_10314.aux_eq_lem_4311 (a : aux_sym_10314) (c : ℝ) (x) : (a.up c).aux_decl_350 x = a.aux_decl_350 x + c := (add_assoc _ _ _).symm

theorem aux_sym_10314.aux_sym_7606.up {a b : aux_sym_10314} (h : a.aux_sym_7606 b) (c : ℝ) : (a.up c).aux_sym_7606 (b.up c) :=
  Relation.ReflTransGen.lift (aux_sym_10314.up · c) (fun a b ⟨S, hT, hw⟩ => ⟨S, hT, fun x x' h h' =>
    (a.aux_eq_lem_4311 c x).trans_le ((add_le_add_left (hw x x' h h') c).trans_eq (b.aux_eq_lem_4311 c x').symm)⟩) _ _ h

theorem aux_sym_10314.aux_eq_lem_5345 (G : ℝ) (a : aux_sym_10314) (wt : ∀ v, a.X v → ℝ) (aux_sym_6643 : ℝ) (h : ∀ x, (a.aux_sym_5931 a.y wt aux_sym_6643).aux_decl_350 x = a.aux_decl_350 x) :
    (a.aux_sym_5931 a.y wt aux_sym_6643).ex F G = a.ex F G :=
  aux_sym_10314.aux_eq_lem_6537 F G
    (aux_sym_10314.aux_sym_7606.of_prod_lem id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun _ => by simp; rfl) fun z _ => (h z).le)
    (aux_sym_10314.aux_sym_7606.of_prod_lem id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun _ => by simp; rfl) fun z _ => (h z).ge)

theorem aux_sym_10314.aux_eq_lem_3481 (G : ℝ) (a : aux_sym_10314) (c : AuxNs119) : (a.shift c).ex F G = a.ex F G := by
  by_cases h : a.T = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact (ite_eq_right h).trans ((congrArg (fun r => Real.exp (r / G)) (a.aux_eq_lem_397 F h c)).trans
      (ite_eq_right h).symm)

theorem aux_sym_10314.aux_eq_lem_2750 {F F' : Flat} (h : AuxNs563 F F') (G : ℝ) (a : aux_sym_10314) : a.ex F' G = a.aux_sym_159.ex F G := by
  rw [aux_sym_10314.ex, aux_sym_10314.aux_eq_lem_4647 h]
  rfl

theorem aux_sym_10314.aux_eq_zero_lem_130 (G : ℝ) {a : aux_sym_10314} (h : a.T = 0) : a.ex F G = 0 := ite_eq_left h

def aux_sym_340.shift (e : aux_sym_340 A) (p : AuxNs119) : aux_sym_340 A := { e with d := fun l => e.d l + p }

omit [Fintype A] in
theorem aux_sym_340.Loc.shift {e e' : aux_sym_340 A} (h : e.Loc e') (p : AuxNs119) : (e.shift p).Loc (e'.shift p) :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, aux_mem_lem_2655 hK (· + p) id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, hw⟩

theorem aux_eq_lem_432 (s : ℝ) (t : aux_sym_340 B) (u : aux_sym_340 A) (k : B → A → ℚ) (z) :
    (aux_sym_307 s t u k).aux_decl_350 z = t.aux_decl_350 (fun l => z (.inl l)) + u.aux_decl_350 fun l => z (.inr l) := aux_sym_340.aux_eq_lem_16271 t u z

private theorem aux_lem_6977 (s : ℝ) (t : aux_sym_340 B) (u : aux_sym_340 A) (k : B → A → ℚ) (z) :
    (aux_sym_307 s t u k).T z = (((t.shift !₂[0, s]).mul u).aux_sym_378 fun _ : Unit => Function.uncurry k).T () z :=
  (Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun _ _ => mul_assoc ..)

theorem aux_lem_33094 {s : ℝ} {t t' : aux_sym_340 B} {u u' : aux_sym_340 A} (h : t.Loc t') (h' : u.Loc u') (k : B → A → ℚ) :
    (aux_sym_307 s t u k).AuxNs57 (aux_sym_307 s t' u' k) := by
  obtain ⟨K, hK, hT, hw⟩ := ((h.shift !₂[0, s]).mul h').aux_sym_378 fun _ : Unit => Function.uncurry k
  exact aux_sym_10314.of_sum_lem_4 hK (fun x => (aux_lem_6977 s t u k x).trans ((hT () x).trans
    (sum_congr rfl fun x' _ => congrArg _ (aux_lem_6977 s t' u' k x').symm)))
    fun x x' h₀ => hw () x x' ((aux_lem_6977 s t' u' k x').symm.trans_ne h₀)

theorem aux_lem_6026 {s : ℝ} {t t' : aux_sym_340 B} {u u' : aux_sym_340 A} (h : t.aux_sym_7606 t') (h' : u.aux_sym_7606 u') (k : B → A → ℚ) :
    (aux_sym_307 s t u k).aux_sym_7606 (aux_sym_307 s t' u' k) :=
  aux_sym_10314.aux_sym_7606.trans (Relation.ReflTransGen.lift (aux_sym_307 s · u k)
      (fun _ _ h => aux_lem_33094 (aux_sym_340.aux_iff_lem_844.1 h).2 (aux_sym_340.Loc.aux_sym_169 u) k) _ _ h)
    (Relation.ReflTransGen.lift (aux_sym_307 s t' · k)
      (fun _ _ h => aux_lem_33094 (aux_sym_340.Loc.aux_sym_169 t') (aux_sym_340.aux_iff_lem_844.1 h).2 k) _ _ h')

theorem eq_of_sum_lem_22 (s : ℝ) (t : aux_sym_340 B) (u : aux_sym_340 A) (φ : B' → B) (ψ : A' → A) {k' : B' → A' → ℚ} {k : B → A → ℚ}
    (h : ∀ f : B → A → ℚ, ∑ β, ∑ α, k' β α * f (φ β) (ψ α) = ∑ β, ∑ α, k β α * f β α) :
    aux_sym_307 s (t.aux_sym_254 φ) (u.aux_sym_254 ψ) k' = aux_sym_307 s t u k := by
  refine congrArg (aux_sym_307 s t u k).auxDef_7188 (funext fun z => ?_)
  simp only [mul_assoc]
  exact h fun β α => t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)

theorem aux_eq_lem_10603 (s : ℝ) (t : aux_sym_340 B) (u : aux_sym_340 A) (k : B → A → ℚ) :
    aux_sym_307 s t u k = aux_sym_307 s t (u.aux_sym_378 k) fun β β' => aux_sym_4076 (β = β') := by
  refine congrArg (aux_sym_307 s t u k).auxDef_7188 (funext fun z => sum_congr rfl fun β _ => ?_)
  refine Eq.trans ?_ ((sum_congr rfl fun _ _ => mul_assoc ..).trans (sum_eq_lem_849 β _)).symm
  exact ((mul_sum ..).trans (sum_congr rfl fun _ _ => (mul_left_comm ..).trans (mul_assoc ..).symm)).symm

theorem aux_lem_7561 {s : ℝ} (t : aux_sym_340 B) {u : aux_sym_340 A} {u' : aux_sym_340 A'} {k : B → A → ℚ} {k' : B → A' → ℚ}
    (h : (u.aux_sym_378 k).Loc (u'.aux_sym_378 k')) : (aux_sym_307 s t u k).AuxNs57 (aux_sym_307 s t u' k') := by
  rw [aux_eq_lem_10603 s t u, aux_eq_lem_10603 s t u']
  exact aux_lem_33094 (aux_sym_340.Loc.aux_sym_169 t) h _

theorem aux_eq_lem_6483 (s : ℝ) (t : aux_sym_340 B) (u : aux_sym_340 A) (k : B → A → ℚ) (c c' : ℝ) :
    aux_sym_307 s (t.up c) (u.up c') k = (aux_sym_307 s t u k).up (c + c') :=
  congrArg ((aux_sym_307 s t u k).aux_sym_5931 (aux_sym_307 s t u k).y (aux_sym_307 s t u k).wt) (add_add_add_comm ..)

theorem aux_lem_1863 (s : ℝ) (t : aux_sym_340 B) (u : aux_sym_340 A) (c : ℚ) (k : B → A → ℚ) :
    (aux_sym_307 s t u fun β α => c * k β α).aux_sym_7606 (aux_sym_307 s t u k) := by
  refine (aux_lem_7561 t (aux_sym_340.Loc.aux_lem_25595 (e := u.aux_sym_378 fun β α => c * k β α) (e' := u.aux_sym_378 k) id
    (fun l _ _ h => h l rfl) (fun _ => c) (aux_mem_lem_1741 c) (fun β x => ?_) fun _ _ _ => le_rfl)).aux_sym_4418
  exact (sum_congr rfl fun _ _ => mul_assoc ..).trans (mul_sum univ (fun α => k β α * u.T α x) c).symm

private theorem aux_lem_7724 (s : ℝ) (t : aux_sym_340 B) (u : aux_sym_340 A) (k : B → A → ℚ) (p q : AuxNs119)
    (h : !₂[0, s] + p = q) (h' : p = !₂[0, -s] + q) :
    ((aux_sym_307 s t u k).shift p).aux_sym_7606 ((aux_sym_307 (-s) u t fun α β => k β α).shift q) := by
  refine aux_sym_10314.aux_sym_7606.of_prod_lem Sum.swap ?_ (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_) fun z _ => ?_
  · rintro (l | l)
    · exact (add_assoc ..).trans (congrArg _ h'.symm)
    · exact ((add_assoc ..).trans (congrArg _ h)).symm
  · rw [prod_const_one, one_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm ..)
  · refine ((aux_eq_lem_432 s t u k z).trans (Eq.symm ((aux_eq_lem_432 (-s) u t (fun α β => k β α) _).trans ?_))).le
    exact add_comm _ _

theorem aux_eq_lem_13785 (G s : ℝ) (t : aux_sym_340 B) (u : aux_sym_340 A) (k : B → A → ℚ) :
    (aux_sym_307 s t u k).ex F G = (aux_sym_307 (-s) u t fun α β => k β α).ex F G := by
  have h : (!₂[0, s] : AuxNs119) + 0 = !₂[0, s] := add_zero _
  have h' : (0 : AuxNs119) = !₂[0, -s] + !₂[0, s] := by
    ext i
    fin_cases i <;> simp
  have h₂ := aux_lem_7724 (-s) u t (fun α β => k β α) _ _ h'.symm (by rw [neg_neg, h])
  rw [neg_neg] at h₂
  rw [← aux_sym_10314.aux_eq_lem_3481 F G _ 0, aux_sym_10314.aux_eq_lem_6537 F G (aux_lem_7724 s t u k _ _ h h') h₂, aux_sym_10314.aux_eq_lem_3481]

theorem aux_eq_lem_10129 (s : ℝ) (t : aux_sym_340 B) (u : aux_sym_340 A) (k : B → A → ℚ) :
    (aux_sym_307 s t u k).aux_sym_159 = aux_sym_307 (-s) t.aux_sym_159 u.aux_sym_159 k := by
  refine congrArg (fun y => (aux_sym_307 s t u k).aux_sym_5931 y (aux_sym_307 s t u k).wt (aux_sym_307 s t u k).aux_sym_6643) (funext ?_)
  rintro (l | l)
  · change aux_sym_4445 (t.d l + !₂[0, s]) = aux_sym_4445 (t.d l) + !₂[0, -s]
    ext i
    fin_cases i <;> simp [aux_sym_4445, add_comm]
  · rfl

end aux_sym_4249.AuxNs65
