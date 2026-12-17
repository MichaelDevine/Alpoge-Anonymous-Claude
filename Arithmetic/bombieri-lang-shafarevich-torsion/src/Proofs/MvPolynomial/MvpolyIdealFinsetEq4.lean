module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly60

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

private theorem list_eq_lem_16 {α β : Type} (P : α → β → Prop) :
    ∀ l : List α, (∀ a ∈ l, ∃ b, P a b) →
      ∃ M : List β, M.length = l.length ∧ ∀ x ∈ l.zip M, P x.1 x.2
  | [], _ => ⟨[], rfl, by simp⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨M, hM, hP⟩ := list_eq_lem_16 P l fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    refine ⟨b :: M, by simp [hM], ?_⟩
    intro x hx
    rw [List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hb
    · exact hP x hx

private theorem of_list_sum_lem_2 {n : ℕ}
    (aux_sym_1264 : ∀ p q : AuxNs2550, (AuxNs2550.add p q).aux_sym_131 n = p.aux_sym_131 n + q.aux_sym_131 n)
    (aux_sym_2720 : ∀ l : List (AuxNs2550 × AuxNs2550),
      (AuxNs2550.aux_decl_468 l).aux_sym_131 n = (l.map fun x => x.1.aux_sym_131 n * x.2.aux_sym_131 n).sum)
    (cs l₁ l₂ : List AuxNs2550) (h : cs.length = l₁.length + l₂.length) :
    (AuxNs2550.add (AuxNs2550.aux_decl_468 ((cs.take l₁.length).zip l₁))
        (AuxNs2550.aux_decl_468 ((cs.drop l₁.length).zip l₂))).aux_sym_131 n =
      (AuxNs2550.aux_decl_468 (cs.zip (l₁ ++ l₂))).aux_sym_131 n := by
  have hz :
      cs.zip (l₁ ++ l₂) = (cs.take l₁.length).zip l₁ ++ (cs.drop l₁.length).zip l₂ := by
    conv_lhs => rw [← List.take_append_drop l₁.length cs]
    exact List.zip_append (by simp [h])
  rw [aux_sym_1264, aux_sym_2720, aux_sym_2720, aux_sym_2720, hz, List.map_append, List.sum_append]

private theorem eq_of_mvpoly_lem_59 {m : ℕ} {f : MvPolynomial (Fin m) ℤ} {c : AuxNs2550}
    (hc : ∀ t ∈ c, ∃ e ∈ f.support, ∀ i : Fin m, t.1.getD i 0 = e i) (ok : ℕ → Bool)
    (h_step_6258 : ∀ v ∈ f.vars, ok v = true) : AuxNs2550.listDef_14 m ok c = true := by
  simp only [AuxNs2550.listDef_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  intro t ht i hi
  obtain ⟨e, he, hte⟩ := hc t ht
  by_cases h0 : e ⟨i, hi⟩ = 0
  · exact Or.inr ((hte ⟨i, hi⟩).trans h0)
  · exact Or.inl (h_step_6258 ⟨i, hi⟩
      ((mem_vars_iff_mem_support _).2 ⟨e, he, Finsupp.mem_support_iff.2 h0⟩))

private theorem lt_of_mvpoly_lem_2 {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) ℤ}
    {c : AuxNs2550} (hc : ∀ t ∈ c, ∃ e ∈ f.support, ∀ i : Fin (n + 1), t.1.getD i 0 = e i)
    (hd : f.degreeOf (Fin.last n) < d) : ∀ t ∈ c, t.1.getD n 0 < d := by
  intro t ht
  obtain ⟨e, he, hte⟩ := hc t ht
  have h := hte (Fin.last n)
  rw [Fin.val_last] at h
  rw [h]
  exact lt_of_le_of_lt (monomial_le_degreeOf _ he) hd

private theorem aux_eq_lem_10723 {n : ℕ} (s : AuxNs6050 n) (sc : AuxNs2933)
    (hs : sc.others = s.others.toList.map Fin.val) (v : Fin (n + 1)) (aux_sym_6589 : s.auxDef_9500 v) :
    sc.aux_decl_1012 n v = true := by
  obtain ⟨hl, ho⟩ := aux_sym_6589
  have h_step_48820 : (v : ℕ) ≠ n := fun h => hl (Fin.ext (by simp [h]))
  have hvo : (v : ℕ) ∉ sc.others := by
    rw [hs]
    simp only [List.mem_map, Finset.mem_toList, not_exists, not_and]
    intro x hx hxv
    exact ho x hx (Fin.ext (by simp [hxv]))
  simp [AuxNs2933.aux_decl_1012, h_step_48820, hvo]

private theorem aux_eq_lem_2130 {n : ℕ} (s : AuxNs6050 n) (sc : AuxNs2933)
    (hs : sc.others = s.others.toList.map Fin.val) (v : Fin (n + 1)) (aux_sym_6589 : s.auxDef_509 v) :
    (sc.aux_decl_1012 n v || v == n) = true := by
  by_cases h_step_756 : v = Fin.last n
  · subst h_step_756
    simp
  · rw [Bool.or_eq_true]
    exact Or.inl (aux_eq_lem_10723 s sc hs v ⟨h_step_756, aux_sym_6589⟩)

theorem aux_lem_17137 : auxDef_9958 := by
  intro h_step_33321 aux_sym_6672 h_step_35614 n ρ aux_sym_5141 hI
  obtain ⟨h_step_10939, h_step_50466⟩ := aux_sym_6672 h_step_33321
  obtain ⟨aux_sym_1264, hsub, hmul, aux_sym_5406, -, h_step_18435, hpd, h_step_19430, h_step_49925, aux_sym_2720, h_step_36384, -, -, -⟩ := h_step_33321
  rw [List.map_append] at hI
  obtain ⟨s, Δ, hF, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, ⟨q₃, h_step_19041⟩, ⟨h_step_55068, h_step_4182⟩, hmem, ⟨N, hcov⟩,
      hnot⟩ :=
    h_step_35614 n (ρ.map (AuxNs2550.aux_sym_131 n)) (aux_sym_5141.map (AuxNs2550.aux_sym_131 n)) hI
  obtain ⟨aux_sym_8921, hlv, hrv, hrd, h_step_37899, h_step_48919, h_step_38058, h_step_20222⟩ := hF
  choose code h_step_55203 h_step_53015 using h_step_10939
  have hls : ∀ p : AuxNs2550, (AuxNs2550.listDef_36 n (List.ofFn s.aux_sym_2463) p).aux_sym_131 n =
      mvpolyAlgHomAevalDef_12 s.aux_sym_2463 (p.aux_sym_131 (n + 1)) := by
    intro p
    rw [h_step_19430 n _ p (List.length_ofFn ..)]
    simp [mvpolyAlgHomAevalDef_12]
  have hG : (AuxNs2550.add (AuxNs2550.mul (code (n + 1) s.leading)
      (AuxNs2550.pow (AuxNs2550.aux_sym_353 n) s.degree)) (code (n + 1) s.remainder)).aux_sym_131 (n + 1) =
      s.auxDef_5703 := by
    rw [aux_sym_1264, hmul, aux_sym_5406, h_step_18435 (n + 1) n n.lt_succ_self, h_step_55203, h_step_55203]
    rfl
  obtain ⟨E, hE⟩ : ∃ E : List AuxNs2550,
      E = AuxNs2550.add (AuxNs2550.mul (code (n + 1) s.leading)
        (AuxNs2550.pow (AuxNs2550.aux_sym_353 n) s.degree)) (code (n + 1) s.remainder) ::
        ((s.others.toList.map Fin.val).zip
          (s.others.toList.map fun x => code (n + 1) (s.aux_sym_4433 x))).map
          fun x => AuxNs2550.aux_sym_60 (AuxNs2550.mul (code (n + 1) s.denominator) (AuxNs2550.aux_sym_353 x.1))
            x.2 := ⟨_, rfl⟩
  have h_step_3192 : E.map (AuxNs2550.aux_sym_131 (n + 1)) =
      s.auxDef_5703 :: s.others.toList.map s.mvpolyDef_168 := by
    rw [hE, List.map_cons, hG, List.zip_map', List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply, hsub, hmul, h_step_18435 (n + 1) x (Nat.lt_succ_of_lt x.isLt), h_step_55203,
      AuxNs6050.mvpolyDef_168]
    rfl
  have h_step_26873 : Ideal.span s.equations = Ideal.ofList (E.map (AuxNs2550.aux_sym_131 (n + 1))) := by
    rw [h_step_3192]
    congr 1
    ext p
    simp [AuxNs6050.equations]
  have h_step_31513 : ∀ e ∈ E, e.aux_sym_131 (n + 1) ∈ s.equations := by
    intro e he
    have h : e.aux_sym_131 (n + 1) ∈ E.map (AuxNs2550.aux_sym_131 (n + 1)) := List.mem_map_of_mem he
    rw [h_step_3192] at h
    simpa [AuxNs6050.equations] using h
  obtain ⟨M, h_step_7713, hM⟩ := list_eq_lem_16 (fun (f : AuxNs2550) (cs : List AuxNs2550) =>
      cs.length = E.length ∧
        (AuxNs2550.aux_decl_468 (cs.zip E)).aux_sym_131 (n + 1) =
          (AuxNs2550.mul (code (n + 1) Δ) f).aux_sym_131 (n + 1))
      (ρ.map (AuxNs2550.trunc n)) (by
        intro f hf
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        refine h_step_50466 (n + 1) E _ ?_
        rw [← h_step_26873, hmul, h_step_55203, h_step_49925]
        exact hmem _ (List.mem_map_of_mem hg))
  obtain ⟨aux_sym_8690, h_step_8071, hC⟩ := list_eq_lem_16
      (fun (e : AuxNs2550) (cf : List AuxNs2550 × List AuxNs2550) =>
        cf.1.length = ρ.length ∧ cf.2.length = aux_sym_5141.length ∧
          (AuxNs2550.mul (AuxNs2550.pow (AuxNs2550.listDef_36 n (List.ofFn s.aux_sym_2463)
              (code (n + 1) Δ)) N)
            (AuxNs2550.pow (AuxNs2550.listDef_36 n (List.ofFn s.aux_sym_2463) e) N)).aux_sym_131 n =
          (AuxNs2550.add (AuxNs2550.aux_decl_468 (cf.1.zip ρ))
            (AuxNs2550.aux_decl_468 (cf.2.zip aux_sym_5141))).aux_sym_131 n)
      E (by
        intro e he
        obtain ⟨cs, hcs, h_step_27494⟩ := h_step_50466 n (ρ ++ aux_sym_5141)
          ((AuxNs2550.mul (AuxNs2550.pow (AuxNs2550.listDef_36 n (List.ofFn s.aux_sym_2463)
              (code (n + 1) Δ)) N)
            (AuxNs2550.pow (AuxNs2550.listDef_36 n (List.ofFn s.aux_sym_2463) e) N)).aux_sym_131 n) (by
            rw [hmul, aux_sym_5406, aux_sym_5406, hls, hls, h_step_55203, List.map_append]
            exact hcov _ (h_step_31513 e he))
        rw [List.length_append] at hcs
        refine ⟨(cs.take ρ.length, cs.drop ρ.length), by simp [hcs], by simp [hcs], ?_⟩
        rw [of_list_sum_lem_2 (aux_sym_1264 n) (aux_sym_2720 n) cs ρ aux_sym_5141 hcs, h_step_27494])
  obtain ⟨sc, aux_sym_9897⟩ : ∃ sc : AuxNs2933, sc = ⟨List.ofFn s.aux_sym_2463,
      s.others.toList.map Fin.val, s.degree, code (n + 1) s.leading, code (n + 1) s.remainder,
      code (n + 1) s.denominator, s.others.toList.map fun x => code (n + 1) (s.aux_sym_4433 x),
      code (n + 1) Δ, code (n + 1) s.discriminant,
      (code (n + 1) s.aux_sym_5131, code (n + 1) s.aux_sym_6079),
      (code (n + 1) q₁, code (n + 1) q₂, code (n + 1) q₃, code (n + 1) h_step_55068), M, N, aux_sym_8690⟩ :=
    ⟨_, rfl⟩
  have h_step_7727 : sc.equations n = E := by
    rw [aux_sym_9897, hE]
    rfl
  have h_step_20654 : (sc.auxDef_5703 n).aux_sym_131 (n + 1) = s.auxDef_5703 := by
    rw [aux_sym_9897]
    exact hG
  refine ⟨sc, ?_, ?_⟩
  swap
  · rw [aux_sym_9897]
    change (AuxNs2550.listDef_36 n (List.ofFn s.aux_sym_2463) (code (n + 1) Δ)).aux_sym_131 n ∉ _
    rw [hls, h_step_55203, List.map_append]
    exact hnot
  rw [aux_sym_9897] at h_step_7727 h_step_20654 ⊢
  simp only [AuxNs2933.check, h_step_7727, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]
  refine ⟨List.length_ofFn .., List.Nodup.map Fin.val_injective (Finset.nodup_toList _), ?_,
    aux_sym_8921, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [h_step_7713, List.length_map], ?_,
    h_step_8071, ?_⟩
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact decide_eq_true y.isLt
  · exact eq_of_mvpoly_lem_59 (h_step_53015 _ _) _ fun v aux_sym_6589 =>
      aux_eq_lem_10723 s _ rfl v (hlv v aux_sym_6589)
  · exact eq_of_mvpoly_lem_59 (h_step_53015 _ _) _ fun v aux_sym_6589 =>
      aux_eq_lem_2130 s _ rfl v (hrv v aux_sym_6589)
  · rw [List.all_eq_true]
    intro t ht
    exact decide_eq_true (lt_of_mvpoly_lem_2 (h_step_53015 _ _) hrd t ht)
  · exact eq_of_mvpoly_lem_59 (h_step_53015 _ _) _ fun v aux_sym_6589 =>
      aux_eq_lem_10723 s _ rfl v (h_step_37899 v aux_sym_6589)
  · rw [List.all_eq_true]
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact eq_of_mvpoly_lem_59 (h_step_53015 _ _) _ fun v aux_sym_6589 =>
      aux_eq_lem_2130 s _ rfl v (h_step_48919 x (Finset.mem_toList.1 hx) v aux_sym_6589)
  · exact eq_of_mvpoly_lem_59 (h_step_53015 _ _) _ fun v aux_sym_6589 =>
      aux_eq_lem_10723 s _ rfl v (h_step_38058 v aux_sym_6589)
  · rw [h_step_36384, aux_sym_1264, hmul, hmul, hpd (n + 1) n n.lt_succ_self, h_step_20654, h_step_55203, h_step_55203, h_step_55203]
    exact h_step_20222
  · rw [h_step_36384, hmul, h_step_55203, h_step_55203, h_step_55203]
    exact hq₁.symm
  · rw [h_step_36384, hmul, h_step_55203, h_step_55203, h_step_55203]
    exact hq₂.symm
  · rw [h_step_36384, hmul, h_step_55203, h_step_55203, h_step_55203]
    exact h_step_19041.symm
  · rw [h_step_36384, hmul, hmul, aux_sym_5406, hpd (n + 1) n n.lt_succ_self, h_step_20654, h_step_55203, h_step_55203, h_step_55203,
      List.length_map, Finset.length_toList]
    exact h_step_4182.symm
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨h1, h2⟩ := hM x hx
    rw [Bool.and_eq_true, beq_iff_eq, h_step_36384]
    exact ⟨h1, h2.symm⟩
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hC x hx
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨h1, h2⟩, (h_step_36384 _ _ _).2 h3⟩

end aux_sym_5167.aux_sym_6953
