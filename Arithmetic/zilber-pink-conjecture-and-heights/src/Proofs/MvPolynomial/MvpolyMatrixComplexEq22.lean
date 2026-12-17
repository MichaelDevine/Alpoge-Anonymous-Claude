import Proofs.MvPolynomial.MvpolyPolyMatrix211

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_604
open aux_sym_9078 Matrix MvPolynomial AuxNs893
open aux_sym_3620 (aux_sym_6058 E AuxNs6792 AuxNs781 Le aux_sym_302 aux_sym_10407 aux_le_lem_6896 aux_le_lem_9176 aux_eq_lem_9873)
open aux_sym_9078.aux_sym_3096 (aux_sym_4958)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

attribute [local irreducible] aux_sym_2832.co aux_sym_3620.E
variable (aux_sym_1573 : AuxNs4987) (aux_sym_6713 : F.mvpolyIdealComplexDef_41) (p1 : aux_sym_3096.aux_sym_918) {j M M' R v : ℕ} (h_step_33566 : aux_sym_3620.aux_sym_6058 R) (hM : 0 < M') (aux_sym_9404 : DetComplexDerivStruct g r M' (aux_sym_1465 g M'))
  (eq : AuxNs5032 g r M' R) (c0 : 8 * M' ^ 2 ≤ R) {π : Fin j → aux_sym_3063 (g * j) (r * j) M' → aux_sym_3063 g r M'}
  (hπ : ∀ p : Fin j → aux_sym_3628 (g + r), (∀ i, p i ∈ aux_sym_10858 g r) →
    aux_sym_3452 j p ∈ aux_sym_10858 (g * j) (r * j) ∧ ∀ k, co M' (aux_sym_3452 j p) k = ∏ i, co M' (p i) (π i k))
  {ι : aux_sym_3063 g r M → aux_sym_3063 g r M'} (hι : ∀ T k, co M T k = co M' T (ι k)) {c₀ : aux_sym_3063 g r M} {I : Fin v → aux_sym_3063 g r M}
include hπ in
theorem prod_eq_lem_10 {p : Fin j → aux_sym_3628 (g + r)} {c : aux_sym_3063 g r M'} (hp : ∀ i, p i ∈ aux_sym_10858 g r ∧ co M' (p i) c ≠ 0) :
    co M' (aux_sym_3452 j p) = (∏ i, co M' (p i) c) • fun k => ∏ i, F.aux_sym_138 (co M') c (p i) (π i k) := funext fun k => by
  rw [(hπ p fun i => (hp i).1).2, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (hp i).2).symm
theorem of_mvpoly_lem_251 (p1 : aux_sym_3096.aux_sym_918) {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {Z : ℕ} (h : aux_sym_4958 f Z (2 ^ Z)) : aux_sym_8115 Z f :=
  ⟨(p1 σ f _ _ h).1, fun m => by exact_mod_cast (p1 σ f _ _ h).2 m⟩
include aux_sym_1573 aux_sym_6713 p1 h_step_33566 hM aux_sym_9404 eq c0 hπ hι
theorem aux_sym_187 (al : ∀ T ∈ aux_sym_10858 g r, subfieldComplexDef_11 F.aux_sym_4014 (co M T) (co M' T)) {e w : ℕ} {f : aux_sym_3063 g r M → (Option (Fin v) → ℂ) → ℂ}
    (hf : ∀ c, AuxNs217 e (f c)) (t : aux_sym_3063 g r M → ℂ) (hw : Fintype.card (aux_sym_3063 g r M) * (e + 1) ^ (v + 1) + j * v ≤ w)
    (c1 : w + 2 + j * Fintype.card (aux_sym_3063 g r M') ≤ R) (c2 : (e + 1) ^ (v + 1) ≤ R) (aux_sym_10146 : 1 + (v + 1) * e ≤ R) (aux_sym_10046 : 1 + j ≤ R)
    {p : Fin j → aux_sym_3628 (g + r)} (hp : ∀ i, p i ∈ aux_sym_10858 g r ∧ co M (p i) c₀ ≠ 0 ∧ ∀ c,
      f c (fun o => o.elim (F.aux_sym_138 (co M) c₀ (p i) c) fun l => F.aux_sym_138 (co M) c₀ (p i) (I l)) = 0 ∧
      f c (fun o => o.elim (t c) fun l => F.aux_sym_138 (co M) c₀ (p i) (I l)) ≠ 0) :
    aux_sym_3452 j p ∈ aux_sym_7681 (g * j) (r * j) M' w (E 2 R) := by
  classical
  have aux_sym_638 : ∀ T k, F.aux_sym_138 (co M) c₀ T k = F.aux_sym_138 (co M') (ι c₀) T (ι k) := fun T k => by simp only [F.aux_sym_138, hι]
  have hp' : ∀ i, p i ∈ aux_sym_10858 g r ∧ co M' (p i) (ι c₀) ≠ 0 := fun i => ⟨(hp i).1, hι _ _ ▸ (hp i).2.1⟩
  refine ⟨(hπ p fun i => (hp i).1).1, fun cc => ?_⟩
  choose P d1 d2 using hf
  choose a ha using fun c => complex_eval_eq_of_mvpoly_lem_5 (d1 c)
  simp only [d2, ha, aux_sym_638] at hp
  obtain ⟨u, hu⟩ : ∃ u, u = fun l => ∏ i, F.aux_sym_138 (co M') (ι c₀) (p i) (π i (cc l)) := ⟨_, rfl⟩
  have aux_sym_1123 := aux_lem_28283 (K := F.aux_sym_4014) ((Set.countable_range t).union (Set.countable_range u))
  generalize hK : aux_decl_91 F.aux_sym_4014 (Set.range t ∪ Set.range u) = K at aux_sym_1123
  have h_step_42480 : IsAlgClosed K := hK ▸ inferInstance
  have aux_sym_10772 : ∀ c, t c ∈ K := fun c => hK ▸ mem_of_complex_lem_103 (Or.inl ⟨c, rfl⟩)
  have aux_sym_2527 : ∀ c, u c ∈ K := fun c => hK ▸ mem_of_complex_lem_103 (Or.inr ⟨c, rfl⟩)
  obtain ⟨s, hs⟩ : ∃ s, s ∉ K := by_contra fun hn => not_countable_complex
    ((Set.countable_coe_iff.1 aux_sym_1123).mono fun s _ => not_not.1 fun z => hn ⟨s, z⟩)
  rcases aux_sym_6351 aux_sym_1573 aux_sym_6713 h_step_33566 hM aux_sym_9404 eq c0 (α₀ := Empty) (α := Fin (w + 2)) (β := Option (aux_sym_3063 g r M × (Option (Fin v) → Fin (e + 1))))
    (by simp; omega) (by simp only [Fintype.card_option, Fintype.card_prod (aux_sym_3063 g r M), Fintype.card_fun, Fintype.card_fin]; omega)
    K (ι c₀) Empty.elim (s • u) (fun o => o.elim s fun x => a x.1 x.2) hp' with ⟨F, f1, f2, y, aux_sym_2616⟩ | ⟨a', b', p', h1, h2, h3, h4⟩
  · have ev : ∀ x : Fin (w + 2) → ℂ, aeval x (rename (Sum.elim Empty.elim id) F) = aeval (Sum.elim Empty.elim x) F :=
      fun x => by rw [aeval_rename]; congr 2; ext (i | i); exacts [i.elim, rfl]
    obtain ⟨F', x⟩ := mvpoly_aeval_ne_zero_of_complex_lem_4 (f := rename (Sum.elim Empty.elim id) F) (fun z => aux_sym_2616 (by rw [← ev, z, map_zero]))
      (of_mvpoly_lem_251 p1 fun x ρ aux_sym_2778 y2 => by rw [ev]; exact f1 _ ρ aux_sym_2778 (by rintro (i | i); exacts [i.elim, y2 i])) (u := u)
      (fun x => by_contra fun z => hs (mem_of_subfield_complex_lem_15 (of_subfield_complex_lem_9 (aux_sym_7729.ev (K := K)
        (P := MvPolynomial.map (Int.castRingHom ℂ) (rename (Sum.elim Empty.elim id) F)) (fun m => by
          rw [coeff_map]; exact intCast_mem K _) (e := fun x l => x none * x (some l)) fun _ => (aux_sym_7729.aux_sym_353 _).mul (aux_sym_7729.aux_sym_353 _))
        aux_sym_2527 (t := x) ((aux_lem_6541 _ _).trans ((ev _).trans f2)) fun y => z ((aux_lem_6541 _ _).symm.trans y))))
      (∏ i, co M' (p i) (ι c₀))
    exact ⟨F', by rw [prod_eq_lem_10 hπ hp']; rw [hu] at x; exact x⟩
  exfalso
  generalize hL : aux_decl_91 K (Set.range (Sum.elim b' fun x : Fin j × Fin v => F.aux_sym_138 (co M') (ι c₀) (p' x.1) (ι (I x.2)))) = L
  have aux_sym_10696 : IsAlgClosed L := hL ▸ inferInstance
  have bL : ∀ o, b' o ∈ L := fun o => hL ▸ mem_of_complex_lem_103 ⟨.inl o, rfl⟩
  have aux_sym_10031 : ∀ i c, co M (p' i) c / co M (p' i) c₀ ∈ L := fun i c => by
    rw [hι, hι]
    refine mem_of_subfield_complex_lem_15 (of_subfield_complex_lem_9 (aux_sym_7729.aux_sym_39 Finset.univ fun m => (aux_sym_7729.const (bL (some (c, m)))).mul
      (aux_sym_7729.aux_decl_100 Finset.univ fun o => of_subfield_complex_lem_2 (aux_sym_7729.aux_sym_353 o) (m o))) (x := fun l => F.aux_sym_138 (co M') (ι c₀) (p' i) (ι (I l)))
      (fun l => hL ▸ mem_of_complex_lem_103 ⟨.inr (i, l), rfl⟩) (t := t c) ?_ fun z => ((hp i).2.2 c).2 ?_)
    · have key := h3 _ (aux_sym_4033.aux_sym_39 Finset.univ (fun m : Option (Fin v) → Fin (e + 1) => ((aux_sym_5746.aux_sym_353 (Sum.inr (Sum.inl (some (c, m))))).mul
        (aux_sym_5746.aux_decl_100 Finset.univ fun o : Option (Fin v) => (aux_sym_5746.pow (f := fun x => o.elim (x (Sum.inr (Sum.inr (i, ι c))))
          fun l => x (Sum.inr (Sum.inr (i, ι (I l))))) (by cases o <;> exact aux_sym_5746.aux_sym_353 _) (m o)).mono
          (Nat.le_of_lt_succ (m o).2))).mono (by simpa using aux_sym_10146)) (by simpa using c2))
      simp only [aux_sym_212, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key ((hp i).2.2 c).1
    · have key := h4 _ (aux_sym_7729.aux_sym_39 Finset.univ fun m : Option (Fin v) → Fin (e + 1) => (aux_sym_7729.aux_sym_353 (Sum.inr (Sum.inl (some (c, m))))).mul
        (aux_sym_7729.aux_decl_100 Finset.univ fun o : Option (Fin v) => of_subfield_complex_lem_2 (f := fun x => o.elim (t c)
          fun l => x (Sum.inr (Sum.inr (i, ι (I l))))) (by cases o; exacts [aux_sym_7729.const (aux_sym_10772 c), aux_sym_7729.aux_sym_353 _]) (m o)))
      simp only [aux_sym_212, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key z
  have mem : ∀ l, a' l ∈ L := fun l => by
    have key := h3 _ (aux_sym_4033.aux_sym_60 ((aux_sym_5746.aux_sym_353 (Sum.inl (Sum.inr l))).mono (by omega)) (((aux_sym_5746.aux_sym_353 (Sum.inr (Sum.inl none))).mul
        (aux_sym_5746.aux_decl_100 Finset.univ fun i => aux_sym_5746.aux_sym_353 (Sum.inr (Sum.inr (i, π i (cc l)))))).mono (by simpa using aux_sym_10046)) (by omega))
    simp only [aux_sym_212, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    rw [sub_eq_zero.1 (key (by rw [hu]; exact sub_self _))]
    refine mul_mem (bL _) (prod_mem fun i _ => mem_of_subfield_complex_lem_15 (aux_lem_18200 (le_of_subfield_complex_lem_2 (le_of_complex_lem_46 L) fun c c' => ?_) (al _ (h2 i).1 _ _)))
    rw [← div_div_div_cancel_right₀ (hι _ _ ▸ (h2 i).2 : co M (p' i) c₀ ≠ 0)]
    exact div_mem (aux_sym_10031 i _) (aux_sym_10031 i _)
  rw [← hL] at mem
  have := aux_lem_451 h1 mem
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod (aux_sym_3063 g r M), Fintype.card_prod (Fin j),
    Fintype.card_fun, Fintype.card_fin] at this
  omega

end aux_sym_2832.aux_sym_604
