module
public import Proofs.ArtinGalois.AbelianHeightsMvpolyPoly572

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

private theorem polynomial_rings_eq_of_abs_lem_6 {α β : Type} (P : α → β → Prop) :
    ∀ l : List α, (∀ a ∈ l, ∃ b, P a b) →
      ∃ M : List β, M.length = l.length ∧ ∀ x ∈ l.zip M, P x.1 x.2
  | [], _ => ⟨[], rfl, by simp⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨M, hM, hP⟩ := polynomial_rings_eq_of_abs_lem_6 P l fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    refine ⟨b :: M, by simp [hM], ?_⟩
    intro x hx
    rw [List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hb
    · exact hP x hx

private theorem polynomial_rings_prop_lem_2026 {n : ℕ}
    (matrix_linear_le_lem_250 : ∀ p q : PolynomialRingsNs810, (PolynomialRingsNs810.add p q).mvpolyPolyProdDef n = p.mvpolyPolyProdDef n + q.mvpolyPolyProdDef n)
    (mvpoly_poly_submodule_exists_lem_6 : ∀ l : List (PolynomialRingsNs810 × PolynomialRingsNs810),
      (PolynomialRingsNs810.polynomialRingsDef_58 l).mvpolyPolyProdDef n = (l.map fun x => x.1.mvpolyPolyProdDef n * x.2.mvpolyPolyProdDef n).sum)
    (cs l₁ l₂ : List PolynomialRingsNs810) (h : cs.length = l₁.length + l₂.length) :
    (PolynomialRingsNs810.add (PolynomialRingsNs810.polynomialRingsDef_58 ((cs.take l₁.length).zip l₁))
        (PolynomialRingsNs810.polynomialRingsDef_58 ((cs.drop l₁.length).zip l₂))).mvpolyPolyProdDef n =
      (PolynomialRingsNs810.polynomialRingsDef_58 (cs.zip (l₁ ++ l₂))).mvpolyPolyProdDef n := by
  have hz :
      cs.zip (l₁ ++ l₂) = (cs.take l₁.length).zip l₁ ++ (cs.drop l₁.length).zip l₂ := by
    conv_lhs => rw [← List.take_append_drop l₁.length cs]
    exact List.zip_append (by simp [h])
  rw [matrix_linear_le_lem_250, mvpoly_poly_submodule_exists_lem_6, mvpoly_poly_submodule_exists_lem_6, mvpoly_poly_submodule_exists_lem_6, hz, List.map_append, List.sum_append]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_252 {m : ℕ} {f : MvPolynomial (Fin m) ℤ} {c : PolynomialRingsNs810}
    (hc : ∀ t ∈ c, ∃ e ∈ f.support, ∀ i : Fin m, t.1.getD i 0 = e i) (ok : ℕ → Bool)
    (h_step_hyp_7150 : ∀ v ∈ f.vars, ok v = true) : PolynomialRingsNs810.absDef_58 m ok c = true := by
  simp only [PolynomialRingsNs810.absDef_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  intro t ht i hi
  obtain ⟨e, he, hte⟩ := hc t ht
  by_cases h0 : e ⟨i, hi⟩ = 0
  · exact Or.inr ((hte ⟨i, hi⟩).trans h0)
  · exact Or.inl (h_step_hyp_7150 ⟨i, hi⟩
      ((mem_vars_iff_mem_support _).2 ⟨e, he, Finsupp.mem_support_iff.2 h0⟩))

private theorem polynomial_rings_lt_of_mvpoly_poly_lem {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) ℤ}
    {c : PolynomialRingsNs810} (hc : ∀ t ∈ c, ∃ e ∈ f.support, ∀ i : Fin (n + 1), t.1.getD i 0 = e i)
    (hd : f.degreeOf (Fin.last n) < d) : ∀ t ∈ c, t.1.getD n 0 < d := by
  intro t ht
  obtain ⟨e, he, hte⟩ := hc t ht
  have h := hte (Fin.last n)
  rw [Fin.val_last] at h
  rw [h]
  exact lt_of_le_of_lt (monomial_le_degreeOf _ he) hd

private theorem polynomial_rings_eq_lem_4774 {n : ℕ} (s : PolynomialRingsNs2026 n) (sc : PolynomialRingsNs964)
    (hs : sc.others = s.others.toList.map Fin.val) (v : Fin (n + 1)) (core_arithmetic_eq_lem_15176 : s.IsArtinGaloisNePred16 v) :
    sc.polynomialRingsDef_1224 n v = true := by
  obtain ⟨hl, ho⟩ := core_arithmetic_eq_lem_15176
  have h_eq_hyp_8526 : (v : ℕ) ≠ n := fun h => hl (Fin.ext (by simp [h]))
  have hvo : (v : ℕ) ∉ sc.others := by
    rw [hs]
    simp only [List.mem_map, Finset.mem_toList, not_exists, not_and]
    intro x hx hxv
    exact ho x hx (Fin.ext (by simp [hxv]))
  simp [PolynomialRingsNs964.polynomialRingsDef_1224, h_eq_hyp_8526, hvo]

private theorem abs_eq_lem_202 {n : ℕ} (s : PolynomialRingsNs2026 n) (sc : PolynomialRingsNs964)
    (hs : sc.others = s.others.toList.map Fin.val) (v : Fin (n + 1)) (core_arithmetic_eq_lem_15176 : s.IsMvpolyPolyNePred v) :
    (sc.polynomialRingsDef_1224 n v || v == n) = true := by
  by_cases h_step_hyp_914 : v = Fin.last n
  · subst h_step_hyp_914
    simp
  · rw [Bool.or_eq_true]
    exact Or.inl (polynomial_rings_eq_lem_4774 s sc hs v ⟨h_step_hyp_914, core_arithmetic_eq_lem_15176⟩)

theorem polynomial_rings_eq_lem_3792 : IsArtinGaloisEqPred1554 := by
  intro h_step_hyp_37732 submodule_le_lem_172 h_eq_hyp_6184 n ρ core_arithmetic_eq_lem_11594 hI
  obtain ⟨h_exp_eq_hyp_4, h_step_hyp_57016⟩ := submodule_le_lem_172 h_step_hyp_37732
  obtain ⟨matrix_linear_le_lem_250, hsub, hmul, deriv_coeff_nat_deg_le_lem_6, -, h_step_hyp_20834, hpd, h_step_hyp_21978, h_step_hyp_56414, mvpoly_poly_submodule_exists_lem_6, h_step_hyp_41222, -, -, -⟩ := h_step_hyp_37732
  rw [List.map_append] at hI
  obtain ⟨s, Δ, hF, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, ⟨q₃, h_le_hyp_5302⟩, ⟨h_step_hyp_62198, h_dvd_hyp_12⟩, hmem, ⟨N, hcov⟩,
      hnot⟩ :=
    h_eq_hyp_6184 n (ρ.map (PolynomialRingsNs810.mvpolyPolyProdDef n)) (core_arithmetic_eq_lem_11594.map (PolynomialRingsNs810.mvpolyPolyProdDef n)) hI
  obtain ⟨IsPolyCoeffNatDegLePred6, hlv, hrv, hrd, h_step_hyp_42908, h_eq_hyp_8556, h_step_hyp_43102, h_step_hyp_22856⟩ := hF
  choose code h_step_hyp_62348 h_step_hyp_59898 using h_exp_eq_hyp_4
  have hls : ∀ p : PolynomialRingsNs810, (PolynomialRingsNs810.polynomialRingsDef_478 n (List.ofFn s.mvpolyPolyDef_320) p).mvpolyPolyProdDef n =
      mvpolyPolyDef_572 s.mvpolyPolyDef_320 (p.mvpolyPolyProdDef (n + 1)) := by
    intro p
    rw [h_step_hyp_21978 n _ p (List.length_ofFn ..)]
    simp [mvpolyPolyDef_572]
  have hG : (PolynomialRingsNs810.add (PolynomialRingsNs810.mul (code (n + 1) s.leading)
      (PolynomialRingsNs810.pow (PolynomialRingsNs810.polynomialRingsDef_42 n) s.degree)) (code (n + 1) s.remainder)).mvpolyPolyProdDef (n + 1) =
      s.degDef_2 := by
    rw [matrix_linear_le_lem_250, hmul, deriv_coeff_nat_deg_le_lem_6, h_step_hyp_20834 (n + 1) n n.lt_succ_self, h_step_hyp_62348, h_step_hyp_62348]
    rfl
  obtain ⟨E, hE⟩ : ∃ E : List PolynomialRingsNs810,
      E = PolynomialRingsNs810.add (PolynomialRingsNs810.mul (code (n + 1) s.leading)
        (PolynomialRingsNs810.pow (PolynomialRingsNs810.polynomialRingsDef_42 n) s.degree)) (code (n + 1) s.remainder) ::
        ((s.others.toList.map Fin.val).zip
          (s.others.toList.map fun x => code (n + 1) (s.mvpolyPolyMvpolyDef_170 x))).map
          fun x => PolynomialRingsNs810.core_arithmetic_prop_lem_12 (PolynomialRingsNs810.mul (code (n + 1) s.denominator) (PolynomialRingsNs810.polynomialRingsDef_42 x.1))
            x.2 := ⟨_, rfl⟩
  have h_step_hyp_3634 : E.map (PolynomialRingsNs810.mvpolyPolyProdDef (n + 1)) =
      s.degDef_2 :: s.others.toList.map s.mvpolyPolyDef_740 := by
    rw [hE, List.map_cons, hG, List.zip_map', List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply, hsub, hmul, h_step_hyp_20834 (n + 1) x (Nat.lt_succ_of_lt x.isLt), h_step_hyp_62348,
      PolynomialRingsNs2026.mvpolyPolyDef_740]
    rfl
  have h_mem_hyp_2074 : Ideal.span s.equations = Ideal.ofList (E.map (PolynomialRingsNs810.mvpolyPolyProdDef (n + 1))) := by
    rw [h_step_hyp_3634]
    congr 1
    ext p
    simp [PolynomialRingsNs2026.equations]
  have h_mem_hyp_2436 : ∀ e ∈ E, e.mvpolyPolyProdDef (n + 1) ∈ s.equations := by
    intro e he
    have h : e.mvpolyPolyProdDef (n + 1) ∈ E.map (PolynomialRingsNs810.mvpolyPolyProdDef (n + 1)) := List.mem_map_of_mem he
    rw [h_step_hyp_3634] at h
    simpa [PolynomialRingsNs2026.equations] using h
  obtain ⟨M, h_step_hyp_8770, hM⟩ := polynomial_rings_eq_of_abs_lem_6 (fun (f : PolynomialRingsNs810) (cs : List PolynomialRingsNs810) =>
      cs.length = E.length ∧
        (PolynomialRingsNs810.polynomialRingsDef_58 (cs.zip E)).mvpolyPolyProdDef (n + 1) =
          (PolynomialRingsNs810.mul (code (n + 1) Δ) f).mvpolyPolyProdDef (n + 1))
      (ρ.map (PolynomialRingsNs810.trunc n)) (by
        intro f hf
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        refine h_step_hyp_57016 (n + 1) E _ ?_
        rw [← h_mem_hyp_2074, hmul, h_step_hyp_62348, h_step_hyp_56414]
        exact hmem _ (List.mem_map_of_mem hg))
  obtain ⟨ConvexMeasureNs1758, h_step_hyp_9172, hC⟩ := polynomial_rings_eq_of_abs_lem_6
      (fun (e : PolynomialRingsNs810) (cf : List PolynomialRingsNs810 × List PolynomialRingsNs810) =>
        cf.1.length = ρ.length ∧ cf.2.length = core_arithmetic_eq_lem_11594.length ∧
          (PolynomialRingsNs810.mul (PolynomialRingsNs810.pow (PolynomialRingsNs810.polynomialRingsDef_478 n (List.ofFn s.mvpolyPolyDef_320)
              (code (n + 1) Δ)) N)
            (PolynomialRingsNs810.pow (PolynomialRingsNs810.polynomialRingsDef_478 n (List.ofFn s.mvpolyPolyDef_320) e) N)).mvpolyPolyProdDef n =
          (PolynomialRingsNs810.add (PolynomialRingsNs810.polynomialRingsDef_58 (cf.1.zip ρ))
            (PolynomialRingsNs810.polynomialRingsDef_58 (cf.2.zip core_arithmetic_eq_lem_11594))).mvpolyPolyProdDef n)
      E (by
        intro e he
        obtain ⟨cs, hcs, h_step_hyp_31154⟩ := h_step_hyp_57016 n (ρ ++ core_arithmetic_eq_lem_11594)
          ((PolynomialRingsNs810.mul (PolynomialRingsNs810.pow (PolynomialRingsNs810.polynomialRingsDef_478 n (List.ofFn s.mvpolyPolyDef_320)
              (code (n + 1) Δ)) N)
            (PolynomialRingsNs810.pow (PolynomialRingsNs810.polynomialRingsDef_478 n (List.ofFn s.mvpolyPolyDef_320) e) N)).mvpolyPolyProdDef n) (by
            rw [hmul, deriv_coeff_nat_deg_le_lem_6, deriv_coeff_nat_deg_le_lem_6, hls, hls, h_step_hyp_62348, List.map_append]
            exact hcov _ (h_mem_hyp_2436 e he))
        rw [List.length_append] at hcs
        refine ⟨(cs.take ρ.length, cs.drop ρ.length), by simp [hcs], by simp [hcs], ?_⟩
        rw [polynomial_rings_prop_lem_2026 (matrix_linear_le_lem_250 n) (mvpoly_poly_submodule_exists_lem_6 n) cs ρ core_arithmetic_eq_lem_11594 hcs, h_step_hyp_31154])
  obtain ⟨sc, mvpoly_poly_supp_mem_lem_114⟩ : ∃ sc : PolynomialRingsNs964, sc = ⟨List.ofFn s.mvpolyPolyDef_320,
      s.others.toList.map Fin.val, s.degree, code (n + 1) s.leading, code (n + 1) s.remainder,
      code (n + 1) s.denominator, s.others.toList.map fun x => code (n + 1) (s.mvpolyPolyMvpolyDef_170 x),
      code (n + 1) Δ, code (n + 1) s.discriminant,
      (code (n + 1) s.wittSubspaceDef_508, code (n + 1) s.IsCoprimeAbsNeZeroPred6),
      (code (n + 1) q₁, code (n + 1) q₂, code (n + 1) q₃, code (n + 1) h_step_hyp_62198), M, N, ConvexMeasureNs1758⟩ :=
    ⟨_, rfl⟩
  have h_step_hyp_8788 : sc.equations n = E := by
    rw [mvpoly_poly_supp_mem_lem_114, hE]
    rfl
  have h_eq_hyp_3642 : (sc.degDef_2 n).mvpolyPolyProdDef (n + 1) = s.degDef_2 := by
    rw [mvpoly_poly_supp_mem_lem_114]
    exact hG
  refine ⟨sc, ?_, ?_⟩
  swap
  · rw [mvpoly_poly_supp_mem_lem_114]
    change (PolynomialRingsNs810.polynomialRingsDef_478 n (List.ofFn s.mvpolyPolyDef_320) (code (n + 1) Δ)).mvpolyPolyProdDef n ∉ _
    rw [hls, h_step_hyp_62348, List.map_append]
    exact hnot
  rw [mvpoly_poly_supp_mem_lem_114] at h_step_hyp_8788 h_eq_hyp_3642 ⊢
  simp only [PolynomialRingsNs964.check, h_step_hyp_8788, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]
  refine ⟨List.length_ofFn .., List.Nodup.map Fin.val_injective (Finset.nodup_toList _), ?_,
    IsPolyCoeffNatDegLePred6, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [h_step_hyp_8770, List.length_map], ?_,
    h_step_hyp_9172, ?_⟩
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact decide_eq_true y.isLt
  · exact polynomial_rings_eq_of_mvpoly_poly_lem_252 (h_step_hyp_59898 _ _) _ fun v core_arithmetic_eq_lem_15176 =>
      polynomial_rings_eq_lem_4774 s _ rfl v (hlv v core_arithmetic_eq_lem_15176)
  · exact polynomial_rings_eq_of_mvpoly_poly_lem_252 (h_step_hyp_59898 _ _) _ fun v core_arithmetic_eq_lem_15176 =>
      abs_eq_lem_202 s _ rfl v (hrv v core_arithmetic_eq_lem_15176)
  · rw [List.all_eq_true]
    intro t ht
    exact decide_eq_true (polynomial_rings_lt_of_mvpoly_poly_lem (h_step_hyp_59898 _ _) hrd t ht)
  · exact polynomial_rings_eq_of_mvpoly_poly_lem_252 (h_step_hyp_59898 _ _) _ fun v core_arithmetic_eq_lem_15176 =>
      polynomial_rings_eq_lem_4774 s _ rfl v (h_step_hyp_42908 v core_arithmetic_eq_lem_15176)
  · rw [List.all_eq_true]
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact polynomial_rings_eq_of_mvpoly_poly_lem_252 (h_step_hyp_59898 _ _) _ fun v core_arithmetic_eq_lem_15176 =>
      abs_eq_lem_202 s _ rfl v (h_eq_hyp_8556 x (Finset.mem_toList.1 hx) v core_arithmetic_eq_lem_15176)
  · exact polynomial_rings_eq_of_mvpoly_poly_lem_252 (h_step_hyp_59898 _ _) _ fun v core_arithmetic_eq_lem_15176 =>
      polynomial_rings_eq_lem_4774 s _ rfl v (h_step_hyp_43102 v core_arithmetic_eq_lem_15176)
  · rw [h_step_hyp_41222, matrix_linear_le_lem_250, hmul, hmul, hpd (n + 1) n n.lt_succ_self, h_eq_hyp_3642, h_step_hyp_62348, h_step_hyp_62348, h_step_hyp_62348]
    exact h_step_hyp_22856
  · rw [h_step_hyp_41222, hmul, h_step_hyp_62348, h_step_hyp_62348, h_step_hyp_62348]
    exact hq₁.symm
  · rw [h_step_hyp_41222, hmul, h_step_hyp_62348, h_step_hyp_62348, h_step_hyp_62348]
    exact hq₂.symm
  · rw [h_step_hyp_41222, hmul, h_step_hyp_62348, h_step_hyp_62348, h_step_hyp_62348]
    exact h_le_hyp_5302.symm
  · rw [h_step_hyp_41222, hmul, hmul, deriv_coeff_nat_deg_le_lem_6, hpd (n + 1) n n.lt_succ_self, h_eq_hyp_3642, h_step_hyp_62348, h_step_hyp_62348, h_step_hyp_62348,
      List.length_map, Finset.length_toList]
    exact h_dvd_hyp_12.symm
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨h1, h2⟩ := hM x hx
    rw [Bool.and_eq_true, beq_iff_eq, h_step_hyp_41222]
    exact ⟨h1, h2.symm⟩
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hC x hx
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨h1, h2⟩, (h_step_hyp_41222 _ _ _).2 h3⟩

end Arithmetic2.AbelianHeights
