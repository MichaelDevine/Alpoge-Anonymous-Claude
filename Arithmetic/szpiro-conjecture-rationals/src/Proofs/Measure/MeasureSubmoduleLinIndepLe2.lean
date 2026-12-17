module

public import Proofs.Measure.MeasureSubmoduleZmod3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1557
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

theorem aux_sym_2305 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  Nat.one_lt_pow j.succ_ne_zero (Fact.out : p.Prime).one_lt
private theorem zmod_eq_lem_244 (n : ℕ) : aux_sym_1611 p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [aux_sym_1611, pow_zero, Nat.div_one, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_modEq _ _).of_dvd (dvd_pow_self p j.succ_ne_zero)
theorem aux_eq_lem_8300 (a b : aux_sym_7019 p j) : zmodDef_53 (a + b) = zmodDef_53 a + zmodDef_53 b :=
  Finsupp.ext fun i => aux_sym_1907 (a i) (b i)
theorem eq_of_zmod_lem_286 (s : ZMod p) (a : aux_sym_7019 p j) : zmodDef_53 ((s.val : ZMod (p ^ (j + 1))) • a) = s • zmodDef_53 a :=
  Finsupp.ext fun i => (aux_sym_2518 _ (a i)).trans (by rw [zmod_eq_lem_244, ZMod.natCast_zmod_val]; rfl)
theorem finsupp_eq_lem_118 (i : ℕ) : zmodDef_53 (aux_sym_253 i : aux_sym_7019 p j) = Finsupp.single i 1 := by
  rw [zmodDef_53, Finsupp.mapRange_single, ← Nat.cast_one (R := ZMod (p ^ (j + 1))), zmod_eq_lem_244, Nat.cast_one]
theorem aux_lem_21082 (g : aux_sym_2902 p j) : LinearIndependent (ZMod p) ![zmodDef_53 (aux_sym_53 g 0), zmodDef_53 (aux_sym_53 g 1)] := by
  obtain ⟨b, -, hb, -⟩ := zmod_eq_lem_14 (p := p) (n := j)
  have base : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : auxDef_270 p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun s t e => ⟨by simpa using congrArg (· 0) e, by simpa using congrArg (· 1) e⟩
  have := base.map' (b g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  ext1 i
  fin_cases i <;> simp [← hb, finsupp_eq_lem_118]

def zmod_aux : OnePoint (ZMod p) → OnePoint (ZMod p)
  | OnePoint.infty => (0 : ZMod p)
  | (_ : ZMod p) => OnePoint.infty
theorem ne_of_zmod_lem_13 (s : OnePoint (ZMod p)) : s ≠ zmod_aux s := by
  induction s using OnePoint.rec
  exacts [OnePoint.infty_ne_coe _, OnePoint.coe_ne_infty _]
theorem lin_indep_zmod_lem_4 {d d' : auxDef_270 p} (h : LinearIndependent (ZMod p) ![d, d']) (s : OnePoint (ZMod p)) :
    LinearIndependent (ZMod p) ![zmodDef_303 p d d' s, zmodDef_303 p d d' (zmod_aux s)] := by
  induction s using OnePoint.rec with
  | infty => exact LinearIndependent.pair_symm_iff.1 (by simpa [zmodDef_303, zmod_aux] using h)
  | coe s => exact (LinearIndependent.pair_add_smul_left_iff s).2 h
theorem aux_ne_zero_lem_46 {d d' : auxDef_270 p} (h : LinearIndependent (ZMod p) ![d, d']) (s : OnePoint (ZMod p)) :
    zmodDef_303 p d d' s ≠ 0 := (lin_indep_zmod_lem_4 h s).ne_zero 0

structure AuxNs3029 (g g' : aux_sym_2902 p j) (s : OnePoint (ZMod p)) : Prop where
  line : aux_sym_9634 (aux_sym_53 g' 0) = aux_sym_4010 (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1)) s
  fld_680 : aux_sym_9634 (aux_sym_53 g' 1) = aux_sym_8286 (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1)) s
  fld_2594 : zmodDef_53 (aux_sym_53 g' 0) = zmodDef_303 p (zmodDef_53 (aux_sym_53 g 0)) (zmodDef_53 (aux_sym_53 g 1)) s
  fld_2517 : zmodDef_53 (aux_sym_53 g' 1) = zmodDef_303 p (zmodDef_53 (aux_sym_53 g 0)) (zmodDef_53 (aux_sym_53 g 1)) (zmod_aux s)
  span : Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g' '' ({0, 1} : Finset ℕ)) =
    Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g '' ({0, 1} : Finset ℕ))
private theorem aux_eq_lem_7090 {a b : aux_sym_7019 p j} (h : LinearIndependent (ZMod p) ![zmodDef_53 a, zmodDef_53 b]) :
    ∃ g : aux_sym_2902 p j, aux_sym_53 g 0 = a ∧ aux_sym_53 g 1 = b := by
  obtain ⟨g, hg⟩ := aux_lem_30523 ![a, b] (by convert h using 1; ext1 i; fin_cases i <;> rfl) Fin.valEmbedding
  exact ⟨g, hg 0, hg 1⟩
theorem aux_lem_7841 (g : aux_sym_2902 p j) (s : OnePoint (ZMod p)) : ∃ g', AuxNs3029 g g' s := by
  have h := aux_lem_21082 g
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨g', e₀, e₁⟩ := aux_eq_lem_7090 (a := aux_sym_53 g 1) (b := aux_sym_53 g 0) (LinearIndependent.pair_symm_iff.1 h)
    refine ⟨g', congrArg aux_sym_9634 e₀, congrArg aux_sym_9634 e₁, congrArg zmodDef_53 e₀, by simp [e₁, zmodDef_303, zmod_aux], ?_⟩
    simp only [Finset.coe_pair, Set.image_pair, e₀, e₁, Set.pair_comm]
  | coe s =>
    have aux_sym_2528 : zmodDef_53 (aux_sym_53 g 0 + (s.val : ZMod (p ^ (j + 1))) • aux_sym_53 g 1) = zmodDef_53 (aux_sym_53 g 0) + s • zmodDef_53 (aux_sym_53 g 1) := by
      rw [aux_eq_lem_8300, eq_of_zmod_lem_286]
    obtain ⟨g', e₀, e₁⟩ := aux_eq_lem_7090 (aux_sym_2528 ▸ (LinearIndependent.pair_add_smul_left_iff s).2 h)
    refine ⟨g', ?_, congrArg aux_sym_9634 e₁, (congrArg zmodDef_53 e₀).trans aux_sym_2528, congrArg zmodDef_53 e₁, ?_⟩
    · rw [e₀, aux_sym_9634, aux_lem_32335, aux_eq_lem_4425]
      rfl
    · simp only [Finset.coe_pair, Set.image_pair, e₀, e₁]
      refine Submodule.ext fun x => ?_
      simp only [Submodule.mem_span_pair]
      exact ⟨fun ⟨a, b, e⟩ => ⟨a, b + a * s.val, by rw [← e]; module⟩,
        fun ⟨a, b, e⟩ => ⟨a, b - a * s.val, by rw [← e]; module⟩⟩

omit [Fact p.Prime] in
theorem aux_lem_32901 (i : ℕ) : aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) i) = aux_sym_271 (p ^ (j + 1)) (aux_sym_5913 i) := finsupp_eq_lem_8 aux_sym_5913 i
theorem aux_lem_18254 (g : aux_sym_2902 p j) : AuxNs2909 (aux_sym_352 (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1))) :=
  (aux_lem_14047 g Fin.valEmbedding).comp (aux_lem_18682 (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1))))
theorem aux_lem_12405 (g : aux_sym_2902 p j) (i : ℕ) : AuxNs2909 (aux_sym_9634 (aux_sym_53 g i)) :=
  (aux_iff_lem_1763.1 (aux_lem_14047 g (⟨fun _ : Unit => i, fun _ _ _ => rfl⟩ : Unit ↪ ℕ))).1 ()
private theorem AuxNs2909.aux_lem_15678 {Γ : Type} [Fintype Γ] {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 E) (h' : AuxNs2909 E') : AuxNs2429 E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm
theorem aux_lem_28708 {E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) :
    ∃ σ : auxDef_4947, aux_decl_574 σ E₁ = aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) 0) ∧ aux_decl_574 σ E₂ = aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) 1) := by
  obtain ⟨σ, e⟩ := conj' hE.1 (aux_lem_18254 1).1 (AuxNs2909.aux_lem_15678 hE (aux_lem_18254 1))
  exact ⟨σ, congrArg (Prod.fst ∘ ·) e, congrArg (Prod.snd ∘ ·) e⟩
private theorem aux_exists_lem_310 {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) : ∃ σ : auxDef_4947, finsetDef_341 p j (aux_decl_574 σ Z) := by
  obtain ⟨I, hI⟩ := aux_sym_5944
  let Γ := (n : I) → Fin (AuxClass.size (n : aux_sym_247))
  let N := Fintype.card (Γ × Fin (p ^ (j + 1) + 1))
  have hN : p ^ (j + 1) + 1 ≤ N := by
    simp only [N, Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  have hq := aux_sym_2305 p j
  have : NeZero N := ⟨by omega⟩
  let e : ZMod N ≃ Γ × Fin (p ^ (j + 1) + 1) := Fintype.equivOfCardEq (ZMod.card N)
  have u : AuxNs2909 (aux_sym_271 N 0) :=
    (aux_iff_lem_1763.1 (aux_lem_25377 (q := N) (by omega) (⟨fun _ : Unit => 0, fun _ _ _ => rfl⟩ : Unit ↪ ℕ))).1 ()
  have u' : AuxNs2909 (Prod.fst ∘ e ∘ aux_sym_271 N 0) :=
    (aux_sym_3104.1 (show AuxNs2909 (aux_sym_352 _ (Prod.snd ∘ e ∘ aux_sym_271 N 0)) from u.comp (aux_lem_18682 e))).1
  obtain ⟨σ, hσ⟩ := conj' (of_finset_lem_335 I).1 u'.1 (AuxNs2909.aux_lem_15678 (of_finset_lem_335 I) u')
  refine ⟨σ, {aux_sym_225 N 0}, fun ω ω' h => hI fun n hn => ?_, fun l hl => ?_⟩
  · have c : aux_sym_271 N 0 ω = aux_sym_271 N 0 ω' := by rw [aux_sym_271, aux_sym_271, h _ (by simp)]
    have : aux_decl_574 σ (aux_sym_9859 I) ω = aux_decl_574 σ (aux_sym_9859 I) ω' := by simp only [hσ, Function.comp, c]
    exact congrFun this ⟨n, hn⟩
  · have := congrArg Prod.fst (Finset.mem_singleton.1 hl)
    simp only [aux_sym_225] at this
    omega
theorem eq_of_zmod_lem_167 {E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {Δ : Type} {Z : aux_sym_1797 → Δ}
    (aux_sym_5944 : Indep (aux_sym_352 E₁ E₂) Z) : ∃ σ : auxDef_4947, aux_decl_574 σ E₁ = aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) 0) ∧
      aux_decl_574 σ E₂ = aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) 1) ∧ finsetDef_341 p j (aux_decl_574 σ Z) := by
  obtain ⟨τ, I, hI, off⟩ := aux_exists_lem_310 (p := p) (j := j) aux_sym_5944.2.1
  have u := aux_lem_18254 (1 : aux_sym_2902 p j)
  have dep : DependsOn (aux_sym_352 (aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) 0)) (aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) 1)))
      (({aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 0), aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 1)} : Finset aux_sym_247) : Set aux_sym_247) := fun ω ω' h => by
    simp only [aux_lem_32901, aux_sym_352, aux_sym_271]
    rw [h _ (by simp), h _ (by simp)]
  have ind := of_finset_lem_76 dep hI (by simp [off])
  obtain ⟨σ, e⟩ := conj' (hE.1.aux_sym_352 aux_sym_5944.2.1) (u.1.aux_sym_352 ind.2.1) fun c => by
    have law : aux_sym_297 (fun ω => aux_decl_574 τ Z ω = c.2) = aux_sym_297 fun ω => Z ω = c.2 := aux_eq_lem_7317 τ (aux_sym_5944.2.1.comp (· = c.2))
    simp only [Prod.ext_iff (y := c)]
    rw [aux_sym_5944.2.2, ind.2.2, law, AuxNs2909.aux_lem_15678 hE u]
  have eZ : aux_decl_574 σ Z = aux_decl_574 τ Z := congrArg (Prod.snd ∘ ·) e
  exact ⟨σ, congrArg (Prod.fst ∘ Prod.fst ∘ ·) e, congrArg (Prod.snd ∘ Prod.fst ∘ ·) e, I, eZ ▸ hI, off⟩
theorem aux_eq_lem_9803 (σ : auxDef_4947) (x : W.M.F) : aux_sym_2804 (σ • x) = aux_sym_2804 x := by rw [aux_sym_2804, aux_sym_2804, ← dist_smul σ x, aux_sym_9332]
theorem eq_of_zmod_lem_278 {q y : aux_sym_6687 W (j + 1)} (hq : Eqv q) (hy : Eqv y) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))}
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (σ : auxDef_4947) (s) : σ • aux_sym_5829 q y E₁ E₂ s = aux_sym_5829 q y (aux_decl_574 σ E₁) (aux_decl_574 σ E₂) s := by
  obtain ⟨u, u', -⟩ := aux_sym_3104.1 (aux_lem_14401 hE s).1
  rw [aux_sym_5829, aux_sym_5795, hq σ _ u, hy σ _ u']
  induction s using OnePoint.rec <;> rfl

variable [W.IsDense]
theorem aux_lem_28234 {x : aux_sym_6687 W (j + 1)} (hx : Eqv x) (g : aux_sym_2902 p j) : (auxDef_9214 aux_sym_5913 g 0).aux_sym_10349 W (x (aux_sym_9634 (aux_sym_53 g 1))) := by
  have u := (aux_sym_3104.1 (aux_lem_18254 (1 : aux_sym_2902 p j))).2.1
  have e : x (aux_sym_9634 (aux_sym_53 g 1)) = aux_sym_7793 _ aux_sym_5913 g • x (aux_sym_9634 (aux_sym_53 1 1)) := by
    rw [hx _ _ u, eq_of_zmod_lem_98 aux_sym_5913 (aux_sym_2305 p j)]
    rfl
  rw [e, aux_sym_788.aux_sym_10349, auxDef_9214, inv_smul_smul]
  refine ((hx.aux_sym_35 u).aux_sym_7447 (I := {aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 1)}) fun ω ω' h => ?_).aux_sym_90
    (Finset.disjoint_singleton.2 fun e => zero_ne_one (aux_sym_5913.injective (congrArg Prod.snd e)))
  rw [aux_lem_32901, aux_sym_271, aux_sym_271, h _ (by simp)]
theorem AuxNs4587.aux_sym_90 {y : W.M.F} (hy : AuxNs4587 p j y) (i : ℕ) : (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_10349 W y := by
  obtain ⟨I, hI, off⟩ := hy
  rw [aux_sym_788.aux_sym_10349, auxDef_9214, map_one, inv_one, one_smul]
  exact hI.aux_sym_90 (by simp [off])

end aux_sym_4249.aux_sym_1256.AuxNs1557
