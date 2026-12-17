import Proofs.ZMod.ZmodPrimeLog5
import Proofs.ZMod.ZmodPrimeCoprime2
import Proofs.General.AuxLeLemmas148
import Proofs.ZMod.ZmodPrimeFinsetEq
import Proofs.General.EvalEqZero
import Proofs.General.AuxLeLemmas138

noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 E
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

private theorem sum_le_of_list_lem_3 {α : Type} (l : List α) (X Y : α → ℝ) (c : ℝ)
    (h : ∀ f ∈ l, X f ≤ Y f + c) : (l.map X).sum ≤ (l.map Y).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith

private theorem list_sum_le_lem_2 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (list_sum_le_lem_2 l x hx).trans (Nat.le_add_left _ _)

private theorem list_sum_le_lem {α : Type} (c b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, c a ≤ b a) → (l.map c).sum ≤ (l.map b).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (list_sum_le_lem c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

private theorem list_sum_le_lem_6 {α β : Type} (g : α → List β) (c : β → ℕ) (b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ((g a).map c).sum ≤ b a) → ((l.flatMap g).map c).sum ≤ (l.map b).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (list_sum_le_lem_6 g c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

private theorem sum_eq_of_list_lem_7 {α : Type} (l : List α) (u : α → ℝ) (N : ℝ) :
    (l.map fun f => u f * N).sum = (l.map u).sum * N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

def listDef_50 (T : AuxNs4834) (aux_sym_5190 : T.V → ℝ) (s : AuxStruct286) : List (aux_sym_7815 (AuxNs3967.aux_sym_6738 T)) := T.rules.flatMap fun r =>
  AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r) :: (AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r) ⊓ AuxNs3967.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r) ⊓ AuxNs3967.up T s false f.P, AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r) ⊓ AuxNs3967.up T s true (.atom (.t r.z {f.ϖ} r.θ))]

variable {T : AuxNs4834} {aux_sym_5190 : T.V → ℝ} {s : AuxStruct286} {m : ℕ}

theorem aux_lem_9543 (h : AuxNs3967.AuxNs327 T s m) (hl : ∀ r ∈ T.rules, 0 ≤ aux_sym_5190 r.z ∧ aux_sym_5190 r.z ≤ T.k) {r : AuxNs441 T.ι T.V}
    (hr : r ∈ T.rules) : (AuxNs4792.t r.z r.T (aux_sym_5190 r.z) : AuxNs4792 T.ι T.V).AuxNs149 T.k :=
  ⟨(show (AuxNs4792.t r.z r.T r.θ : AuxNs4792 T.ι T.V).AuxNs149 T.k from (h.wf.rule r hr).1).1, hl r hr⟩

theorem sum_le_lem_28 (h : AuxNs3967.AuxNs327 T s m) (hl : ∀ r ∈ T.rules, 0 ≤ aux_sym_5190 r.z ∧ aux_sym_5190 r.z ≤ T.k) :
    (∀ x ∈ listDef_50 T aux_sym_5190 s, x.AuxNs366 (AuxNs3967.aux_sym_6738.AuxNs149 T m) ∧ aux_decl_877 x ≤ 35 * m ^ 3) ∧
    ((listDef_50 T aux_sym_5190 s).map aux_decl_877).sum ≤ 35 * m ^ 3 ∧ ∀ r ∈ T.rules, AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r) ∈ listDef_50 T aux_sym_5190 s ∧
      (AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r) ⊓ AuxNs3967.up T s false (r.K T.o)) ∈ listDef_50 T aux_sym_5190 s ∧
      ∀ f ∈ r.pl, (AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r) ⊓ AuxNs3967.up T s false f.P) ∈ listDef_50 T aux_sym_5190 s ∧
        (AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r) ⊓ AuxNs3967.up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ listDef_50 T aux_sym_5190 s := by
  have hk : T.k ≤ m := h.k
  have h_step_45318 : ∀ r ∈ T.rules, (AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r)).AuxNs366 (AuxNs3967.aux_sym_6738.AuxNs149 T m) := fun r hr =>
    (aux_sym_4781.AuxNs2484.aux_lem_7430 T s m (aux_lem_17460 h) r.z r.T _ (aux_lem_9543 h hl hr)).mono fun _ ha => ha.1
  have h_step_16661 : ∀ r ∈ T.rules, (AuxNs3967.up T s false (r.K T.o)).AuxNs366 (AuxNs3967.aux_sym_6738.AuxNs149 T m) := fun r hr =>
    (aux_sym_4781.AuxNs2484.aux_lem_24078 T s m (aux_lem_17460 h) _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have h_step_21422 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (AuxNs3967.up T s false f.P).AuxNs366 (AuxNs3967.aux_sym_6738.AuxNs149 T m) := fun r hr f hf =>
    (aux_sym_4781.AuxNs2484.aux_lem_24078 T s m (aux_lem_17460 h) _ ((aux_sym_4781.AuxNs2484.aux_lem_15161 T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have h_step_33997 : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (AuxNs3967.up T s true (.atom (.t r.z {f.ϖ} r.θ))).AuxNs366 (AuxNs3967.aux_sym_6738.AuxNs149 T m) := fun r hr f hf =>
    (aux_sym_4781.AuxNs2484.aux_lem_7430 T s m (aux_lem_17460 h) r.z {f.ϖ} r.θ ((aux_sym_4781.AuxNs2484.aux_lem_10638 T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have aux_sym_3246 : ∀ x ∈ listDef_50 T aux_sym_5190 s, x.AuxNs366 (AuxNs3967.aux_sym_6738.AuxNs149 T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h_step_45318 r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h_step_45318 r hr, h_step_16661 r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h_step_45318 r hr, h_step_21422 r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h_step_45318 r hr, h_step_33997 r hr f hf⟩
    · simp at hx
  set c := 7 * m ^ 2
  have aux_sym_10764 : ∀ (b : Bool) x, aux_decl_877 (AuxNs3967.up T s b x) ≤ c * aux_decl_877 x := fun b x => aux_sym_4781.AuxNs2484.aux_lem_13064 T s m (aux_lem_17460 h) b x
  have h_step_39066 : ∀ r ∈ T.rules,
      ((AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r) :: (AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r) ⊓ AuxNs3967.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r) ⊓ AuxNs3967.up T s false f.P, AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r) ⊓ AuxNs3967.up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          aux_decl_877).sum ≤ c * (3 * aux_decl_877 (r.K T.o)) := by
    intro r hr
    have hS1 : aux_decl_877 (AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r)) ≤ c := by simpa [aux_decl_205, aux_decl_877] using aux_sym_10764 true (aux_decl_205 aux_sym_5190 r)
    have hK := aux_sym_10764 false (r.K T.o)
    have aux_sym_7039 : ((r.pl.flatMap fun f =>
        [AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r) ⊓ AuxNs3967.up T s false f.P, AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r) ⊓ AuxNs3967.up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          aux_decl_877).sum ≤ (r.pl.map fun f => c * (aux_decl_877 f.P + 1 + 1 + 1)).sum := by
      refine list_sum_le_lem_6 _ _ _ r.pl fun f _ => ?_
      have h1 := aux_sym_10764 false f.P
      have h2 : aux_decl_877 (AuxNs3967.up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [aux_decl_877] using aux_sym_10764 true (.atom (.t r.z {f.ϖ} r.θ))
      show aux_decl_877 (AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r)) + aux_decl_877 (AuxNs3967.up T s false f.P) +
        (aux_decl_877 (AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r)) + aux_decl_877 (AuxNs3967.up T s true (.atom (.t r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have aux_sym_2965 := (aux_sym_4781.AuxNs2484.aux_lem_15161 T h.wf r hr).1
    have htwo : (r.pl.map fun f => aux_decl_877 f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (aux_decl_877 f.P + 1)).sum :=
      list_sum_le_lem _ _ r.pl fun f _ => by
        have := aux_sym_4249.AuxNs4096.AuxNs5507.aux_le_lem_5951 f.P
        omega
    rw [List.sum_map_mul_left] at aux_sym_7039 htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * aux_decl_877 (r.K T.o) = c + c * (r.pl.map fun f => aux_decl_877 f.P + 1).sum := by rw [aux_sym_2965]; ring
    have e0 : aux_decl_877 (AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r) ⊓ AuxNs3967.up T s false (r.K T.o)) =
        aux_decl_877 (AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r)) + aux_decl_877 (AuxNs3967.up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have h_step_25190 : ((listDef_50 T aux_sym_5190 s).map aux_decl_877).sum ≤ 35 * m ^ 3 := by
    have h1 := list_sum_le_lem_6 _ aux_decl_877 (fun r => c * (3 * aux_decl_877 (r.K T.o))) T.rules h_step_39066
    have h2 : (T.rules.map fun r => c * (3 * aux_decl_877 (r.K T.o))).sum = c * 3 * (T.rules.map fun r => aux_decl_877 (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((listDef_50 T aux_sym_5190 s).map aux_decl_877).sum ≤ c * 3 * (T.rules.map fun r => aux_decl_877 (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨aux_sym_3246 x hx, (list_sum_le_lem_2 _ _ (List.mem_map_of_mem hx)).trans h_step_25190⟩, h_step_25190, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r) :: (AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r) ⊓ AuxNs3967.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r) ⊓ AuxNs3967.up T s false f.P, AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r) ⊓ AuxNs3967.up T s true (.atom (.t r.z {f.ϖ} r.θ))]) →
      x ∈ listDef_50 T aux_sym_5190 s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))

section
variable {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : AuxNs3967.AuxNs1724 T s m dp w ε)

theorem aux_lem_18212 (hH : AuxNs3967.AuxNs327 T s m) (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) {r : AuxNs441 T.ι T.V} (hr : r ∈ T.rules)
    {f : AuxNs5604 T.ι T.V} (hf : f ∈ r.pl) (S : L.𝔏) :
    L.aux_sym_9982 r f S (L.ev T false (r.K T.o)) ≤ dp r.z f.ϖ * (f.g * s.N) * (AuxStruct315.rel S (L.ev T false f.P) +
      AuxStruct315.rel S (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) + 10 * w * ε := by
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set aux_sym_6746 := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, h_step_40765⟩ := aux_sym_4781.AuxNs2484.aux_lem_15161 T hH.wf r hr
  obtain ⟨h_step_19603, h_step_15656⟩ := h_step_40765 f hf
  have h_step_33556 : aux_decl_877 f.P ≤ T.k := ((aux_sym_4781.AuxNs2484.aux_lem_10638 T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have h_step_21640 := aux_sym_4781.AuxNs2484.aux_lem_24078 T s m (aux_lem_17460 hH) f.P h_step_19603
  have h_step_38972 := aux_sym_4781.AuxNs2484.aux_lem_24078 T s m (aux_lem_17460 hH) (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨h_step_15656, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have aux_sym_2965 : aux_decl_877 (AuxNs3967.up T s false f.P) + aux_decl_877 (AuxNs3967.up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := aux_sym_4781.AuxNs2484.aux_lem_13064 T s m (aux_lem_17460 hH) false f.P
    have h2 := aux_sym_4781.AuxNs2484.aux_lem_13064 T s m (aux_lem_17460 hH) false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    have h3 : aux_decl_877 (aux_sym_7815.atom (AuxNs4792.t T.o {f.ϖ} (f.g + r.θ)) : aux_sym_7815 (AuxNs4792 T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * aux_decl_877 f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (h_step_33556.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * aux_decl_877 f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.aux_sym_7907 r hr f hf S (P ⊓ O) K
  have e2 := L.aux_sym_1447 r hr f hf (P ⊓ O) K
  have h_step_1573 : P ⊓ O ≤ K := (aux_sym_4781.AuxNs2484.eval_le_lem_23 T s L.val r).2 f hf
  rw [show AuxStruct315.rel (P ⊓ O) K = 0 by simp [AuxStruct315.rel, inf_eq_left.mpr h_step_1573], mul_zero] at e2
  have aux_sym_7858 := L.aux_sym_1935 r hr f hf (AuxNs3967.up T s false f.P) (AuxNs3967.up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have aux_sym_755 := L.aux_sym_7907 r hr f hf S aux_sym_6746 O
  have aux_sym_6595 := L.aux_sym_1447 r hr f hf S P
  have aux_sym_8197 := L.aux_sym_1447 r hr f hf S aux_sym_6746
  have h_step_33036 : L.aux_sym_9982 r f aux_sym_6746 O ≤ 7 * w * ε :=
    (auxDef_8917 L).aux_le_lem_6816 (aux_lem_17460 hH) hε hw r hr f hf
  have aux_sym_8291 : L.io P O ≤ 3 * w * ε := (auxDef_8917 L).eval_le_of_option_lem_2 hε none _ _ h_step_21640 h_step_38972 aux_sym_2965
  change L.aux_sym_9982 r f S (P ⊓ O) ≤ L.aux_sym_9982 r f S P + L.aux_sym_9982 r f S O + L.io P O at aux_sym_7858
  change L.io P O ≤ 3 * w * ε at aux_sym_8291
  change L.aux_sym_9982 r f S K ≤ c * (AuxStruct315.rel S P + AuxStruct315.rel S aux_sym_6746) + 10 * w * ε
  rw [mul_add]
  linarith

theorem sum_le_lem_289 (hH : AuxNs3967.AuxNs327 T s m) (hl : ∀ r ∈ T.rules, 0 ≤ aux_sym_5190 r.z ∧ aux_sym_5190 r.z ≤ T.k) (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w)
    {r : AuxNs441 T.ι T.V} (hr : r ∈ T.rules) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * AuxStruct315.rel (L.ev T true (aux_decl_205 aux_sym_5190 r)) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (AuxStruct315.rel (L.ev T true (aux_decl_205 aux_sym_5190 r)) (L.ev T false f.P) +
        AuxStruct315.rel (L.ev T true (aux_decl_205 aux_sym_5190 r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum +
        14 * (m : ℝ) * (w : ℝ) * ε / s.N := by
  obtain ⟨-, -, h_step_15953, -, -, hlen, -⟩ := aux_sym_4781.AuxNs2484.aux_lem_10638 T hH.wf T.k le_rfl r hr
  have hN := s.aux_sym_2120
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hH.aux_sym_1412
    have h2 := hH.N
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have h_step_16459 : 1 ≤ m := by exact_mod_cast hm1
  have aux_sym_9143 := hH.k
  have h_step_22746 : (AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r)).AuxNs366 (fun a => AuxNs3967.aux_sym_6738.AuxNs149 T m a ∧ AuxNs3967.aux_sym_6738.optionDef_3 T (some r.z) a) :=
    aux_sym_4781.AuxNs2484.aux_lem_7430 T s m (aux_lem_17460 hH) r.z r.T _ (aux_lem_9543 hH hl hr)
  have h_step_42528 : (AuxNs3967.up T s false (r.K T.o)).AuxNs366 (fun a => AuxNs3967.aux_sym_6738.AuxNs149 T m a ∧ AuxNs3967.aux_sym_6738.optionDef_3 T none a) :=
    aux_sym_4781.AuxNs2484.aux_lem_24078 T s m (aux_lem_17460 hH) (r.K T.o) (hH.wf.rule r hr).2.1
  have h_step_41470 : aux_decl_877 (AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r)) ≤ 7 * m ^ 2 := by
    have h1 : aux_decl_877 (AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r)) ≤ 7 * m ^ 2 * aux_decl_877 (aux_decl_205 aux_sym_5190 r) :=
      aux_sym_4781.AuxNs2484.aux_lem_13064 T s m (aux_lem_17460 hH) true (aux_decl_205 aux_sym_5190 r)
    simpa [aux_decl_205, aux_decl_877] using h1
  have h_step_13535 : aux_decl_877 (AuxNs3967.up T s false (r.K T.o)) ≤ 7 * m ^ 3 := by
    have h1 := aux_sym_4781.AuxNs2484.aux_lem_13064 T s m (aux_lem_17460 hH) false (r.K T.o)
    have h2 : aux_decl_877 (r.K T.o) ≤ m := h_step_15953.trans aux_sym_9143
    calc aux_decl_877 (AuxNs3967.up T s false (r.K T.o)) ≤ 7 * m ^ 2 * aux_decl_877 (r.K T.o) := h1
      _ ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ h2
      _ = 7 * m ^ 3 := by ring
  have h_step_38127 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right h_step_16459 (by norm_num)
  have aux_sym_2965 : aux_decl_877 (AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r)) + aux_decl_877 (AuxNs3967.up T s false (r.K T.o)) ≤ w := by omega
  have h_step_26491 : ((AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r)).eval L.val ⊔ (AuxNs3967.up T s false (r.K T.o)).eval L.val) ⊓
      L.val (G.AuxStruct286.aux_sym_23 T.dep s r.ω r.γ) ≤ (AuxNs3967.up T s false (r.K T.o)).eval L.val := by
    have hc : ((G.AuxStruct286.M T.dep s : aux_sym_7815 (AuxNs3967.aux_sym_6738 T)).eval L.val ⊓ L.val (G.AuxStruct286.aux_sym_23 T.dep s r.ω r.γ)) ⊔
        (G.AuxStruct286.AuxStruct4 T.dep s : aux_sym_7815 (AuxNs3967.aux_sym_6738 T)).eval L.val ≤ (AuxNs3967.up T s false (r.K T.o)).eval L.val :=
      (aux_sym_4781.AuxNs2484.eval_le_lem_23 T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (aux_sym_4781.AuxNs2484.eval_le_lem T s L.val true (aux_decl_205 aux_sym_5190 r)) (aux_sym_4781.AuxNs2484.eval_le_lem T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have h_step_42523 : ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
      AuxStruct315.rel (L.ev T true (aux_decl_205 aux_sym_5190 r)) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.aux_sym_9982 r f (L.ev T true (aux_decl_205 aux_sym_5190 r)) (L.ev T false (r.K T.o))).sum -
        L.Ψ (some r.z) (L.ev T true (aux_decl_205 aux_sym_5190 r)) - L.Ψ none (L.ev T false (r.K T.o)) + ε :=
    L.aux_sym_1049 r hr _ _ (h_step_22746.mono fun _ h => h.1) (h_step_42528.mono fun _ h => h.1) (h_step_22746.mono fun _ h => h.2)
      (h_step_42528.mono fun _ h => h.2) aux_sym_2965
      (fun β => (aux_sym_4781.AuxNs2484.eval_le_lem T s L.val true (aux_decl_205 aux_sym_5190 r)).trans (aux_sym_4781.AuxNs2484.eval_le_lem_2 T s L.val β)) h_step_26491
  have hTS : -((3 * (aux_decl_877 (AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r)) : ℝ) - 2) * ε) ≤ L.Ψ (some r.z) (L.ev T true (aux_decl_205 aux_sym_5190 r)) :=
    (auxDef_8917 L).eval_le_of_option_lem (some r.z) _ h_step_22746 ((Nat.le_add_right _ _).trans aux_sym_2965)
  have hTK : -((3 * (aux_decl_877 (AuxNs3967.up T s false (r.K T.o)) : ℝ) - 2) * ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) :=
    (auxDef_8917 L).eval_le_of_option_lem none _ h_step_42528 ((Nat.le_add_left _ _).trans aux_sym_2965)
  have h_step_12256 : (aux_decl_877 (AuxNs3967.up T s true (aux_decl_205 aux_sym_5190 r)) : ℝ) + aux_decl_877 (AuxNs3967.up T s false (r.K T.o)) ≤ w := by exact_mod_cast aux_sym_2965
  have h_step_44231 : -L.Ψ (some r.z) (L.ev T true (aux_decl_205 aux_sym_5190 r)) - L.Ψ none (L.ev T false (r.K T.o)) + ε ≤ 3 * w * ε := by
    have := mul_le_mul_of_nonneg_right h_step_12256 hε
    nlinarith
  have h_step_17281 : (r.pl.map fun f => L.aux_sym_9982 r f (L.ev T true (aux_decl_205 aux_sym_5190 r)) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (AuxStruct315.rel (L.ev T true (aux_decl_205 aux_sym_5190 r)) (L.ev T false f.P) +
        AuxStruct315.rel (L.ev T true (aux_decl_205 aux_sym_5190 r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N +
      r.pl.length * (10 * w * ε) := by
    have h := sum_le_of_list_lem_3 r.pl (fun f => L.aux_sym_9982 r f (L.ev T true (aux_decl_205 aux_sym_5190 r)) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ * f.g * (AuxStruct315.rel (L.ev T true (aux_decl_205 aux_sym_5190 r)) (L.ev T false f.P) +
        AuxStruct315.rel (L.ev T true (aux_decl_205 aux_sym_5190 r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) * s.N) (10 * w * ε) fun f hf => by
        have := aux_lem_18212 L hH hε hw hr hf (L.ev T true (aux_decl_205 aux_sym_5190 r))
        linarith
    rwa [sum_eq_of_list_lem_7] at h
  have hC : (r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N := by
    simp only [← mul_assoc]
    exact sum_eq_of_list_lem_7 _ _ _
  rw [hC] at h_step_42523
  have h_step_36817 : (r.pl.length : ℝ) ≤ m := by exact_mod_cast hlen.trans aux_sym_9143
  have hwe : 0 ≤ (w : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have h_step_3376 : (r.pl.length : ℝ) * (10 * w * ε) ≤ 10 * m * w * ε := by
    have := mul_le_mul_of_nonneg_right h_step_36817 hwe
    nlinarith
  have h3 : 3 * (w : ℝ) * ε ≤ 4 * m * w * ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have aux_sym_2075 : s.N * (14 * (m : ℝ) * (w : ℝ) * ε / s.N) = 14 * (m : ℝ) * (w : ℝ) * ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, aux_sym_2075]
  have hrw : s.N * (((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) *
      AuxStruct315.rel (L.ev T true (aux_decl_205 aux_sym_5190 r)) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N - r.γ * s.N) *
      AuxStruct315.rel (L.ev T true (aux_decl_205 aux_sym_5190 r)) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith

theorem aux_le_lem_8813 {𝒲 : List (aux_sym_7815 (AuxNs3967.aux_sym_6738 T))} (hε : 0 ≤ ε) (hw : ∀ x ∈ 𝒲, aux_decl_877 x ≤ w) {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} (ζ : AuxNs1028.AuxNs5297 W T.n) (σ : ℝ)
    (E : G.AuxStruct196 T.dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (h_step_21885 : L.listEvalDef T 𝒲 ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : aux_sym_7815 (AuxNs4792 T.ι T.V)) (h₁ : AuxNs3967.up T s b u ∈ 𝒲) (h₂ : (AuxNs3967.up T s b u ⊓ AuxNs3967.up T s b' u') ∈ 𝒲) :
    |AuxStruct315.rel (L.ev T b u) (L.ev T b' u') - AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' u) (G.aux_sym_7206 s ζ E σ y' u')| ≤
      2 * (w * ε) := by
  have aux_sym_2965 : ∀ x ∈ 𝒲, (aux_decl_877 x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw x hx) hε
  have e₁ := le_trans (h_step_21885 _ h₁) (aux_sym_2965 _ h₁)
  have e₂ := le_trans (h_step_21885 _ h₂) (aux_sym_2965 _ h₂)
  rw [aux_sym_4781.AuxNs2484.zmod_eval_of_prime_lem T s p W ζ σ E y' hy b u, aux_sym_4781.AuxNs2484.zmod_eval_of_prime_lem T s p W ζ σ E y' hy b' u']
  exact le_of_le_of_eq (aux_sym_4781.aux_le_lem_4358 (L.ev T b u) (L.ev T b' u') _ _ (w * ε) (w * ε) e₁ e₂) (two_mul _).symm
end

theorem aux_lem_27220 {Q : ℕ} {J : ℝ} (hH : AuxNs3967.AuxNs327 T s m) (hl : ∀ r ∈ T.rules, 0 ≤ aux_sym_5190 r.z ∧ aux_sym_5190 r.z ≤ T.k)
    (h_step_35628 : 0 ≤ J) (hF : zmodPrimeListDef_4 T s m Q J (listDef_50 T aux_sym_5190 s)) : zmodPrimeDef_6 T aux_sym_5190 s m Q J := by
  have hT := hH.wf
  intro M hM h_step_19980
  obtain ⟨q, hq, h_step_44009, aux_sym_5010, h_step_31961⟩ := hF M hM h_step_19980
  have h_step_15765 : 0 < J := aux_sym_4781.lt_of_prime_lem_6 hq h_step_35628 aux_sym_5010
  refine ⟨q, hq, h_step_44009, aux_sym_5010, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := h_step_31961 y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_step_3452, h_step_9502, hU, h_step_52631, h_step_11501, h_step_23599⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, h_step_3452, h_step_9502, hU, h_step_52631, h_step_11501, fun y' hy' => ?_⟩
  have h0 := aux_sym_4781.AuxNs2484.aux_lem_24803 T _ J q y e p y' hT hV hy'
  obtain ⟨aux_sym_3246, -, hmem⟩ := sum_le_lem_28 hH hl
  have key := aux_le_lem_8813 L (by positivity) (fun x hx => (aux_sym_3246 x hx).2) ζ σ E y' h0 (h_step_23599 y' hy')
  have aux_sym_4142 := aux_sym_4781.AuxNs2484.aux_le_lem_3378 T _ J q y e hT h_step_15765 hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have h_step_39066 := sum_le_lem_289 L hH hl (by positivity) (by omega) hr
  obtain ⟨-, -, -, h_step_29846, h_step_20840, hlen, aux_sym_7039⟩ := aux_sym_4781.AuxNs2484.aux_lem_10638 T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g ∧ aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h_step_48525 := aux_sym_4142 r hr f hf
    have h2' := aux_sym_7039 f hf
    refine ⟨mul_nonneg h_step_48525.1 h2'.1, ?_⟩
    have := mul_le_mul h_step_48525.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨aux_sym_9176, hC⟩ := aux_sym_4781.sum_le_of_list_lem r.pl (fun f => aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨m₁, m₂, m₃⟩ := hmem r hr
  have ht := aux_sym_4781.sum_le_of_list_lem_20 r.pl (fun f => aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g)
    (fun f => AuxStruct315.rel (L.ev T true (aux_decl_205 aux_sym_5190 r)) (L.ev T false f.P))
    (fun f => AuxStruct315.rel (L.ev T true (aux_decl_205 aux_sym_5190 r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' (aux_decl_205 aux_sym_5190 r)) (G.aux_sym_7206 s ζ E σ y' f.P))
    (fun f => AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' (aux_decl_205 aux_sym_5190 r)) (G.aux_sym_7206 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (AuxStruct315.rel (L.ev T true (aux_decl_205 aux_sym_5190 r)) (L.ev T false (r.K T.o)))
    (AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' (aux_decl_205 aux_sym_5190 r)) (G.aux_sym_7206 s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    (key _ _ _ _ m₁ m₂) (fun f hf => ⟨key _ _ _ _ m₁ (m₃ f hf).1, key _ _ _ _ m₁ (m₃ f hf).2⟩) h_step_39066
  have he := aux_sym_4781.AuxNs2484.aux_le_lem_385 T.k m _ r.γ s.N hk hH.k hH.aux_sym_1412 aux_sym_9176 hC h_step_29846 h_step_20840
  rw [sub_zero]
  exact ht.trans (add_le_add le_rfl he)

theorem aux_lem_2634 {A : aux_sym_279} {d : AuxNs273 A} {S : aux_sym_4781.AuxNs2854 d T.n} {b C Q : ℕ} {J t : ℝ}
    (pre : aux_sym_4781.AuxStruct286.AuxNs940 S b C J t (100 * m ^ 3)) (hH : AuxNs3967.AuxNs327 T s m) (hl : ∀ r ∈ T.rules, 0 ≤ aux_sym_5190 r.z ∧ aux_sym_5190 r.z ≤ T.k)
    (h_step_35628 : 0 ≤ J) (tol : (100 * m ^ 3) ^ 12 ≤ Q) : zmodPrimeDef_6 T aux_sym_5190 s m Q J :=
  have ok := sum_le_lem_28 hH hl
  aux_lem_27220 hH hl h_step_35628 (of_sum_lem_21 pre hH tol (fun x hx => (ok.1 x hx).1) ok.2.1)

end aux_sym_5167.AuxNs6095
