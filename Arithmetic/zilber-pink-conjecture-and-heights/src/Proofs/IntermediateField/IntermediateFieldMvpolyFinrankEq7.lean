import Proofs.Matrix.MatrixFinrankSubmoduleMem5

set_option autoImplicit false
noncomputable section
namespace AuxNs1671
open aux_sym_6671 aux_sym_6671.L AuxNs6218 aux_sym_9078.F AuxNs576 MvPolynomial Module
open aux_sym_9078 (aux_sym_5591)
open aux_sym_2832 (AuxNs1460.mono AuxNs1460.aux_decl_400)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_sym_168 {t : Set ℂ} (ht : t.Finite) (h : t ⊆ aux_sym_4014) : ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ a ∈ t, σ a = a := by
  obtain ⟨E, e1, e2, aux_sym_7858⟩ := aux_sym_2832.subfield_complex_le_lem ht h
  obtain ⟨ζ, z⟩ := Field.exists_primitive_element ℚ E
  refine ⟨ζ, aux_sym_2832.iff_of_complex_lem_70.1 (aux_sym_7858 ζ.2), fun σ s a u => ?_⟩
  have : ∀ b ∈ IntermediateField.adjoin ℚ {ζ}, σ (b : E) = b := fun b hb => by
    induction hb using IntermediateField.adjoin_induction with
    | mem x hx => rw [hx]; exact s
    | algebraMap q => simp
    | add _ _ _ _ a b => simp [a, b]
    | inv _ _ a => simp [a]
    | mul _ _ _ _ a b => simp [a, b]
  exact this ⟨a, e2 u⟩ (z.ge trivial)
theorem aux_eq_lem_11557 {S S' : AuxNs576} {R : S.A → S'.A → Prop} (cl : ∃ 𝓡 : Set (MvPolynomial (S.κ ⊕ S'.κ) ℂ), (∀ f ∈ 𝓡, aux_sym_2832.Over aux_sym_4014 f) ∧
    ∀ p ∈ S.X, ∀ p' ∈ S'.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → ((∀ f ∈ 𝓡, eval (Sum.elim (a • S.θ p) (b • S'.θ p')) f = 0) ↔ R p p')) :
    ∃ t : Set ℂ, t.Finite ∧ t ⊆ aux_sym_4014 ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ t, σ a = a) →
    ∀ p p' p₁ p₁', R p p' → AuxNs39 S.X S.θ σ p p₁ → AuxNs39 S'.X S'.θ σ p' p₁' → R p₁ p₁' := by
  obtain ⟨𝓡, r1, r2⟩ := cl
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset 𝓡).1 (IsNoetherian.noetherian (Ideal.span 𝓡))
  refine ⟨⋃ f ∈ s, (fun m => f.coeff m) '' f.support, s.finite_toSet.biUnion fun f _ => f.support.finite_toSet.image _, ?_, ?_⟩
  · exact Set.iUnion₂_subset fun f u => Set.image_subset_iff.2 fun m _ => r1 f (s1 u) m
  rintro σ hσ p p' p₁ p₁' h ⟨a1, a2, c, c0, e⟩ ⟨aux_sym_8407, aux_sym_6691, c', h_step_5013, e'⟩
  refine (r2 p₁ a2 p₁' aux_sym_6691 _ _ (inv_ne_zero c0) (inv_ne_zero h_step_5013)).1 fun f hf => ?_
  rw [e, e', inv_smul_smul₀ c0, inv_smul_smul₀ h_step_5013]
  refine (show Submodule.span _ (s : Set _) ≤ RingHom.ker (eval _) from Submodule.span_le.2 fun f u => ?_) (s2.le (Submodule.subset_span hf))
  have := congrArg σ ((r2 p a1 p' aux_sym_8407 1 1 one_ne_zero one_ne_zero).2 h f (s1 u))
  rw [eval_eq, map_sum, map_zero] at this
  refine (eval_eq _ _).trans (Eq.trans (Finset.sum_congr rfl fun m v => ?_) this)
  rw [map_mul, hσ _ (Set.mem_biUnion u ⟨m, v, rfl⟩), map_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rcases i with i | i <;> simp
theorem aux_lem_184 {G : Type} [Group G] {H K G₁ : Subgroup G} (h : K ≤ G₁) (f : (H.subgroupOf G₁).FiniteIndex) :
    ∃ T : Set G, T.Finite ∧ ∀ δ ∈ K, ∃ δ' ∈ T, δ' ∈ K ∧ δ'⁻¹ * δ ∈ H := by
  let φ : K → G₁ ⧸ H.subgroupOf G₁ := fun δ => (⟨δ.1, h δ.2⟩ : G₁)
  refine ⟨_, Set.finite_range fun q => (Function.invFun φ q).1, fun δ u => ⟨_, ⟨φ ⟨δ, u⟩, rfl⟩, Subtype.prop _, ?_⟩⟩
  exact Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (Function.invFun_eq (f := φ) ⟨⟨δ, u⟩, rfl⟩))
theorem aux_lem_12394 {κ κ' : Type} {u u' : κ → ℂ} {v v' : κ' → ℂ} (h : aux_sym_5591 (fun i : κ × κ' => u i.1 * v i.2) fun i => u' i.1 * v' i.2)
    (a : u' ≠ 0) (b : v' ≠ 0) : aux_sym_5591 u u' ∧ aux_sym_5591 v v' := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 a
  obtain ⟨j, hj⟩ := Function.ne_iff.1 b
  have e : ∀ i j, u' i * v' j = s * (u i * v j) := fun i j => congrFun e (i, j)
  have z := mul_ne_zero_iff.1 (right_ne_zero_of_mul ((e i j).symm.trans_ne (mul_ne_zero hi hj)))
  exact ⟨⟨s * v j / v' j, div_ne_zero (mul_ne_zero s0 z.2) hj, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, e]; ring⟩,
    ⟨s * u i / u' i, div_ne_zero (mul_ne_zero s0 z.1) hi, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, mul_comm, e]; ring⟩⟩

variable {g r M : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r}
def AuxStruct77 (𝔲 : aux_sym_2832.Sub r) (n : ℕ) (l : B.L r) (x : B.P r) : Prop := aux_sym_5787 l x ∧ aux_sym_2832.aux_decl_215 g 𝔲 ≤ l.1 ∧ aux_sym_2832.aux_sym_179 l.1 x.1 ⊆ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_sym_2974 𝔲 x.1) x.1 ∧
  B.E.aux_sym_179 l.2 (B.aux_decl_311 x) ⊆ B.E.aux_sym_179 (B.E.aux_decl_364 (B.aux_decl_311 x)) (B.aux_decl_311 x) ∧ aux_sym_2832.aux_sym_5355 l.1 x.1 + B.E.aux_sym_5355 l.2 (B.aux_decl_311 x) = n
variable (a : AuxStruct182) (x₀ : AuxStruct44) (aux_sym_8424 : auxDef_6380)
include a x₀ aux_sym_8424
theorem aux_sym_7983 {γ : aux_sym_9078.aux_sym_5458 (g + r)} (i : aux_sym_2832.AuxNs3229 γ) {δ : aux_sym_5527 B.D.n} (d : δ ∈ B.D.aux_sym_5807 3) :
    (∀ x ∈ B.X r, aux_sym_192 γ δ x ∈ B.X r ∧ B.E.sd (B.aux_decl_311 (aux_sym_192 γ δ x)) = B.E.sd (B.aux_decl_311 x)) ∧
    ∀ l : B.L r, ∃ l' : B.L r, (∀ N, aux_sym_1601 l N → aux_sym_1601 l' N) ∧ ∀ n, ∀ x ∈ B.X r, AuxStruct77 𝔲 n l x → AuxStruct77 𝔲 n l' (aux_sym_192 γ δ x) := by
  obtain ⟨η, e, -, t1, t2⟩ := (aux_sym_8424 g r B).1 γ i δ d
  refine ⟨fun x h => ⟨(t1 x h).1, by rw [(t1 x h).2]; exact aux_lem_13846 x₀ e ((B.aux_sym_10405.2.1 _ _).2 ⟨B.aux_sym_10830.2.2.2.2.1.1 h.1.2, h.2⟩)⟩, fun l => ?_⟩
  obtain ⟨l', c1, c2, aux_sym_10146, aux_sym_10046⟩ := t2 l
  refine ⟨l', aux_sym_10146, fun n x h ⟨g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654⟩ => ?_⟩
  obtain ⟨-, u1, aux_sym_8753⟩ := aux_sym_2832.aux_lem_4573 a.G a.l i c1
  obtain ⟨-, -, aux_sym_10939, u4⟩ := aux_sym_8753 _ h.1
  have h_step_45198 := ((aux_sym_2832.aux_lem_4573 a.G a.l i (aux_sym_2832.aux_lem_30314 a.G a.l i 𝔲 h.1)).2.2 _ h.1).2.2.1
  obtain ⟨-, v1, v2, v3, -⟩ := aux_eq_lem_4146 x₀ e g1.2
  have aux_sym_5719 := (aux_eq_lem_4146 x₀ e (aux_lem_4423 (aux_lem_32166 g1.2.1))).2.1
  refine ⟨(aux_sym_10046 x g1).1, u1 _ g2, aux_sym_10939.ge.trans ((Set.image_mono aux_sym_8244).trans h_step_45198.le), ?_, ?_⟩
  · rw [(t1 x h).2, c2, v3, ← v1, ← aux_sym_5719]; exact Set.image_mono aux_sym_10718
  · rw [(t1 x h).2, c2, v2, ← aux_sym_1654]; exact congrArg (· + _) u4
theorem aux_lem_11821 (aux_sym_3555 : auxDef_3978) (aux_sym_4494 : auxDef_13348) {𝒯} (aux_sym_9404 : aux_sym_2832.DetComplexDerivStruct g r M 𝒯) (M0 : 0 < M) (N : ℕ) : ∃ 𝒩 : Set (B.L r), 𝒩.Finite ∧
    ∀ n l, ∀ x ∈ B.X r, AuxStruct77 𝔲 n l x → aux_sym_1601 l N → ∃ l' ∈ 𝒩, ∃ z ∈ aux_sym_1032 M {x}, AuxStruct77 𝔲 n l' z := by
  obtain ⟨c, F, c0, f, hr⟩ := aux_sym_3555 g r B
  choose 𝒩 n1 aux_sym_6544 using fun p : aux_sym_5527 B.E.n × B.D.AuxNs3719 => (aux_sym_4494 g r B).2 p.1 p.2 c N c0
  obtain ⟨G, hG⟩ := aux_sym_9404.fin
  obtain ⟨T, t1, t2⟩ := aux_lem_184 (aux_sym_10111 x₀.lv B.D (one_dvd 3)) ((x₀.idx B.D).1 M M0).2
  choose! τ _ hτ using fun (γ : aux_sym_9078.aux_sym_5458 (g + r)) (i : aux_sym_2832.AuxNs3229 γ) δ d => (aux_sym_7983 (𝔲 := 𝔲) (B := B) (δ := δ) a x₀ aux_sym_8424 i d).2
  refine ⟨_, ((G.finite_toSet.prod t1).prod (f.biUnion fun p _ => n1 p)).image fun q => τ q.1.1⁻¹ q.1.2⁻¹ q.2, fun n l x h aux_sym_1573 sz => ?_⟩
  obtain ⟨γ, i, δ, d, p, m, re⟩ := hr x h
  obtain ⟨u1, aux_sym_8753⟩ := aux_sym_7983 (𝔲 := 𝔲) a x₀ aux_sym_8424 i d
  obtain ⟨l₁, s1, s2⟩ := aux_sym_8753 l
  obtain ⟨g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654⟩ := s2 n x h aux_sym_1573
  obtain ⟨l₂, aux_sym_1112, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ := (aux_sym_6544 p _ _ re (s1 N sz)).2 g1
  obtain ⟨γ', aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := (hG γ i).2
  obtain ⟨δ', aux_sym_9620, aux_sym_4065, aux_sym_3922⟩ := t2 δ d
  have i' := aux_sym_2832.aux_lem_7420 a.l aux_sym_1492
  refine ⟨_, ⟨((γ', δ'), l₂), ⟨⟨aux_sym_1323, aux_sym_9620⟩, Set.mem_biUnion m aux_sym_1112⟩, rfl⟩, _, ⟨_, aux_sym_4257, _, aux_sym_3922, x, rfl, (aux_lem_29333 a i i' _ _ h).symm⟩,
    hτ _ i' _ (inv_mem aux_sym_4065) l₂ n _ (u1 x h).1 ⟨aux_sym_5404, aux_sym_7089 _ g2, aux_sym_9087.le.trans aux_sym_8244, by rw [aux_sym_6691]; exact aux_sym_10718, ?_⟩⟩
  rw [aux_sym_6691, ← aux_sym_1654, le_antisymm (aux_sym_2832.aux_le_lem_2017 aux_sym_8407 _) ((aux_sym_2832.aux_le_lem_9442 a.l g1.1 aux_sym_5404.1 aux_sym_9087.ge).trans (aux_sym_2832.aux_le_lem_2017 inf_le_right _))]

omit aux_sym_8424 in
set_option maxHeartbeats 800000 in
theorem aux_lem_26564 (aux_sym_9828 : aux_sym_2902.auxDef_11408) (aux_sym_3763 : aux_sym_4730.auxDef_3040) : auxDef_11978 := by
  classical
  intro aux_sym_4629 aux_sym_8424 aux_sym_3555 l1 aux_sym_4494 aux_sym_6281 al mk sl S g
  refine AuxNs1460.mono (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (al g) (mk S g)) (AuxNs1460.aux_decl_400 (sl S g) (AuxNs1460.aux_decl_400 (a.b.fld_134 g) (a.b.fld_2453 g)))) ?_
  rintro M M0 ⟨⟨al, mk⟩, sl, ⟨c₀, 𝒯, hg⟩, am⟩ h3 f b
  have bs := fun D => (S.C D).base M M0 h3
  have L := (l1 g b.r b.B).2
  have ad := fun (b : aux_sym_6119 g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have h_step_36735 : ∀ (b : aux_sym_6119 g M), ∀ x ∈ b.B.X b.r, (f b).aux_sym_251.sd x + finrank ℚ b.𝔲 = aux_sym_5355 (aux_sym_2974 b.𝔲 x) x := fun b x hx =>
    (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _).1 _ x (((l1 g b.r b.B).2 _ x).1 (ad b x hx)).1 le_sup_right).2
  have inv : ∀ (b : aux_sym_6119 g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ aux_sym_1032 M {p}, x ∈ b.B.X b.r ∧ aux_sym_5355 (aux_sym_2974 b.𝔲 x) x = aux_sym_5355 (aux_sym_2974 b.𝔲 p) p ∧
      aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 b.𝔲 x.1) x.1 = aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 b.𝔲 p.1) p.1 ∧ b.B.E.sd (b.B.aux_decl_311 x) = b.B.E.sd (b.B.aux_decl_311 p) ∧
      b.B.D.sd x.2 = b.B.D.sd p.2 ∧ ∀ c, b.AuxNs176 c p → b.AuxNs176 c x := by
    rintro b p hp _ ⟨γ, u, δ, v, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    have i := aux_sym_2832.aux_sym_9218 a.l u
    have d := aux_sym_10111 x₀.lv _ h3 v
    have t := (aux_sym_7983 (𝔲 := b.𝔲) a x₀ aux_sym_8424 i d).1 p hp
    exact ⟨t.1, (aux_eq_lem_825 aux_sym_8424 l1 b.𝒟.symm i d hp).2.2, ((aux_sym_2832.aux_lem_4573 a.G a.l i (aux_sym_2832.aux_lem_30314 a.G a.l i _ hp.1)).2.2 _ hp.1).2.2.2, t.2,
      aux_lem_13846 x₀ (((x₀.lv _ 3).1 δ).1 d).1 hp.2, fun c => Or.imp (aux_lem_6031 a b.𝒟.symm i) (aux_lem_28735 x₀ aux_sym_3763 d)⟩
  have aux_sym_3836 : ∀ (b : aux_sym_6119 g M) (σ : ℂ ≃+* ℂ) p p₁, σ (aux_sym_9078.ex (1 / (2 * M ^ 2))) = aux_sym_9078.ex (1 / (2 * M ^ 2)) → σ ((S.C b.B.D).ζ M) = (S.C b.B.D).ζ M →
      AuxNs39 (b.B.X b.r) (b.θ S) σ p p₁ → aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 b.𝔲 p₁.1) p₁.1 = aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 b.𝔲 p.1) p.1 ∧ b.B.D.sd p₁.2 = b.B.D.sd p.2 := by
    rintro b σ p p₁ aux_sym_7014 aux_sym_619 ⟨h1, h2, h⟩
    obtain ⟨u, v⟩ := aux_lem_12394 (u := fun i => σ (b.𝒟.θ p.1 i)) (v := fun i => σ ((S.C b.B.D).θ M p.2 i))
      (by simp only [aux_sym_2838, map_mul] at h; exact h) (b.𝒟.aux_sym_82 h2.1) ((bs _).1.model.ne _ h2.2)
    have e1 := (((a.G.f.fld_2746 _ _ _ _ _ _ _ _ _ b.𝒟.model (am _ _ b.𝒟).1).2.2 σ aux_sym_7014).2 _ _ ⟨h1.1, h2.1, u⟩).1
    have e2 := aux_sym_2832.AuxNs462.finrank_eq_lem_9 a.l (D := b.𝒟) (am _ _ _) h1.1
    have aux_sym_7858 := aux_sym_2832.AuxNs462.finrank_eq_lem_9 a.l (D := b.𝒟) (am _ _ _) h2.1
    obtain ⟨x1, aux_sym_9368⟩ := (S.C b.B.D).ex M σ M0 h3 aux_sym_619
    obtain ⟨y, w, m1, aux_sym_1112⟩ := x1 _ h1.2
    obtain ⟨-, aux_sym_2778, s, s0, y2⟩ := aux_sym_9368 _ _ _ m1 aux_sym_1112
    obtain ⟨s', h_step_51066, h_step_28263⟩ := v
    obtain ⟨δ, d, e⟩ := ((bs _).1.sep y aux_sym_2778 _ h2.2).1 ⟨s' * s⁻¹, mul_ne_zero h_step_51066 (inv_ne_zero s0), by
      rw [y2, h_step_28263, mul_smul, inv_smul_smul₀ s0]⟩
    exact ⟨aux_sym_7858.symm.trans ((congrArg (· + _) e1).trans e2), by rw [e, aux_lem_13846 x₀ (((x₀.lv _ M).1 δ).1 d).1 aux_sym_2778, (aux_sym_4629 S _ σ _ _ _ m1).1]⟩
  let J := {l : b.B.L b.r × ℕ // ∃ x, AuxStruct77 b.𝔲 l.2 l.1 x}
  choose x₁ hx₁ using fun j : J => j.2
  choose 𝔮 h_step_15204 aux_sym_2540 aux_sym_993 t E' e' h s1 s2 R aux_sym_7098 aux_sym_9858 using fun j : J => sl h3 f b _ _ (hx₁ j).1 (hx₁ j).2.1
  let G := fun (j : J) (p : b.B.P b.r) (p' : (b.B.up (h j)).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up (h j)).X b.r ∧
    ∃ x ∈ aux_sym_1032 M {p}, ∃ x' ∈ aux_sym_1032 (B := b.B.up (h j)) M {p'}, aux_sym_9112 j.1.1 (h_step_15204 j) (t j) x x' ∧ AuxStruct77 b.𝔲 j.1.2 j.1.1 x
  have aux_sym_5504 : ∀ (j : J), ∀ p ∈ b.B.X b.r, ∀ x ∈ aux_sym_1032 M {p}, AuxStruct77 b.𝔲 j.1.2 j.1.1 x → ∃ p', G j p p' := fun j p hp x u v =>
    let ⟨x', w⟩ := (s2 j x v.1).2.2
    ⟨x', hp, ⟨w.2.1.1, w.2.2.2.1.1⟩, x, u, x', aux_mem_lem_2483 rfl, w, v⟩
  have aux_sym_6713 : ∀ p ∈ b.B.X b.r, AuxStruct77 b.𝔲 (finrank ℚ b.𝔲) (aux_sym_2832.aux_decl_215 g b.𝔲, ⊥) p := fun p hp => by
    have n := ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm p hp).2.1
    have e := finrank_eq_lem_40 n.2
    have z : finrank ℝ ↥(aux_sym_4713 (⊥ : aux_sym_5898 b.B.E.n) ⊓ b.B.E.pp (b.B.aux_decl_311 p)) ≤ 0 :=
      (Submodule.finrank_mono inf_le_left).trans (finrank_eq_lem_83.trans (finrank_bot _ _)).le
    have m := (((a.l.fld_1691 g b.r).2.2 _ hp.1).2.2.2.2.2 _ b.𝒟.symm).2.2.1
    exact ⟨n, le_rfl, aux_sym_2832.aux_subset_lem_45 le_sup_right _, aux_subset_lem_219 bot_le, by dsimp only at e ⊢; omega⟩
  obtain ⟨p₀, hp₀⟩ := ((f b).spec.sub _ (f b).spec.top).1.2.1
  refine ⟨J, _, R, G, fun j => j.1.2, finrank ℂ (aux_sym_9078.aux_sym_3628 (g + b.r)) + finrank ℝ (aux_sym_3583 b.B.E.n ℝ),
    ⟨⟨(_, _), p₀, aux_sym_6713 p₀ hp₀⟩, fun p hp => aux_sym_5504 _ p hp p (aux_mem_lem_2483 rfl) (aux_sym_6713 p hp)⟩, fun j => ⟨?_, ?_, ?_, fun c => ?_⟩⟩
  · exact (hx₁ j).2.2.2.2.ge.trans (add_le_add (Submodule.finrank_le _) ((Nat.div_le_self _ _).trans (Submodule.finrank_le _)))
  · rintro p p' ⟨hp, hp', x, u, x', v, w, g1, g2, aux_sym_8244, aux_sym_10718, -⟩
    refine ⟨(aux_sym_9858 j p hp p' hp').2 ⟨x, u, x', v, w⟩, ?_⟩
    obtain ⟨aux_sym_3129, aux_sym_2778, -⟩ := inv b p hp x u
    have y2 : aux_sym_5355 (aux_sym_2974 (aux_sym_2540 j) x') x' = aux_sym_5355 (aux_sym_2974 (aux_sym_2540 j) p') p' := (inv ⟨_, _, aux_sym_993 j, b.B.up (h j)⟩ p' hp' x' v).2.1
    have h_step_28263 : _ + finrank ℚ (aux_sym_2540 j) = aux_sym_5355 (aux_sym_2974 (aux_sym_2540 j) p') p' := h_step_36735 ⟨_, _, aux_sym_993 j, b.B.up (h j)⟩ p' hp'
    have aux_sym_9215 := h_step_36735 b p hp
    have h_step_20990 := (aux_sym_6281 g b.r b.B _ _ (h j) _ _ _ b.𝔲 _ _ x x' (s1 j) g2 (s2 j x g1).1 w).1
    have h_step_31393 := (((L _ x).2 g1).2.2.2 _ ((L _ x).1 (ad b x aux_sym_3129)).1).2.2.2.1 fun z q => ⟨aux_sym_8244 q.1, aux_sym_10718 q.2⟩
    have h_step_34923 := (s2 j x g1).2.1
    have h_step_15348 := aux_sym_7098 j
    show (f ⟨_, _, aux_sym_993 j, b.B.up (h j)⟩).aux_sym_251.sd p' + (R j).lam ≤ (f b).aux_sym_251.sd p
    omega
  · obtain ⟨t₁, t1, t2, aux_sym_9222⟩ := aux_eq_lem_11557 (R j).cl
    obtain ⟨ζ, aux_sym_7014, aux_sym_619⟩ := mk b.r b.𝔲 b.𝒟 h3 b.B
    obtain ⟨ξ, aux_sym_2634, aux_sym_6603⟩ := aux_sym_168 ((((t1.insert ζ).insert (aux_sym_9078.ex (1 / (2 * M ^ 2)))).insert ((S.C b.B.D).ζ M)).insert ((S.C b.B.E).ζ M))
      (Set.insert_subset (aux_sym_2832.iff_of_complex_lem_70.2 (bs _).2) (Set.insert_subset (aux_sym_2832.iff_of_complex_lem_70.2 (bs _).2)
        (Set.insert_subset (aux_sym_2832.aux_mem_lem_50 M0) (Set.insert_subset (aux_sym_2832.iff_of_complex_lem_70.2 aux_sym_7014) t2))))
    refine ⟨ξ, aux_sym_2634, ?_⟩
    rintro σ hσ p p' p₁ p₁' ⟨hp, hp', x, u, x', v, w, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654⟩ c1 c2
    have h_step_14060 := aux_sym_6603 σ hσ
    simp only [Set.forall_mem_insert] at h_step_14060
    obtain ⟨h_step_36088, h_step_43116, h_step_38197, h_step_28937, h_step_14060⟩ := h_step_14060
    obtain ⟨y, u', y', v', w'⟩ := (aux_sym_9858 j _ c1.2.1 _ c2.2.1).1 (aux_sym_9222 σ h_step_14060 _ _ _ _ ((aux_sym_9858 j p hp p' hp').2 ⟨x, u, x', v, w⟩) c1 c2)
    refine ⟨c1.2.1, c2.2.1, y, u', y', v', w', w'.1, g2, ?_⟩
    obtain ⟨a0, -, a1, a2, -⟩ := inv b p hp x u
    obtain ⟨aux_sym_3389, -, aux_sym_8407, aux_sym_6691, -⟩ := inv b p₁ c1.2.1 y u'
    obtain ⟨-, -, a3 : aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 (aux_sym_2540 j) x'.1) x'.1 = aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 (aux_sym_2540 j) p'.1) p'.1, -, aux_sym_6438 : b.B.E.sd x'.2 = b.B.E.sd p'.2, -⟩ :=
      inv ⟨_, _, aux_sym_993 j, b.B.up (h j)⟩ p' hp' x' v
    obtain ⟨-, -, aux_sym_5404 : aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 (aux_sym_2540 j) y'.1) y'.1 = aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 (aux_sym_2540 j) p₁'.1) p₁'.1, -, aux_sym_9087 : b.B.E.sd y'.2 = b.B.E.sd p₁'.2, -⟩ :=
      inv ⟨_, _, aux_sym_993 j, b.B.up (h j)⟩ p₁' c2.2.1 y' v'
    have d1 := (aux_sym_3836 b σ _ _ h_step_38197 h_step_43116 c1).1
    obtain ⟨d2 : aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 (aux_sym_2540 j) p₁'.1) p₁'.1 = aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_sym_2974 (aux_sym_2540 j) p'.1) p'.1, d3 : b.B.E.sd p₁'.2 = b.B.E.sd p'.2⟩ :=
      aux_sym_3836 ⟨_, _, aux_sym_993 j, b.B.up (h j)⟩ σ _ _ h_step_38197 h_step_36088 c2
    obtain ⟨m, hm⟩ := (aux_sym_619 σ h_step_28937 p hp).2 _ c1
    have aux_sym_5663 := (aux_sym_4629 S _ σ _ _ _ hm).1
    obtain ⟨e1, e2, -⟩ := a.l.fld_1646 g b.r _ _ _ b.𝔲 _ _ _ (s1 j) g2 (s2 j x g1).1 w.2.1 w.2.2.1
    obtain ⟨aux_sym_7858, aux_sym_755, -⟩ := a.l.fld_1646 g b.r _ _ _ b.𝔲 _ _ _ (s1 j) g2 (s2 j y w'.1).1 w'.2.1 w'.2.2.1
    have aux_sym_6595 := (s2 j x g1).1.aux_eq_lem_13396 a.l (s2 j y w'.1).1
    have aux_sym_8197 := w.2.2.1.aux_eq_lem_13396 a.l w'.2.2.1
    have h_step_33036 : _ ≤ aux_sym_2832.aux_sym_5355 (_ ⊓ aux_sym_2832.aux_sym_2974 b.𝔲 x.1) x.1 := aux_sym_2832.aux_le_lem_9442 a.l g1.1 ((ad b x a0).1.aux_sym_9307 a.l) aux_sym_8244
    have f1 := (aux_sym_6281 g b.r b.B _ _ (h j) _ _ _ b.𝔲 _ _ x x' (s1 j) g2 (s2 j x g1).1 w).2.1
    have f2 := (aux_sym_6281 g b.r b.B _ _ (h j) _ _ _ b.𝔲 _ _ y y' (s1 j) g2 (s2 j y w'.1).1 w').2.1
    have aux_sym_2616 := aux_le_lem_10471 x₀ g1.2 (aux_lem_4423 (aux_lem_32166 g1.2.1)) aux_sym_10718
    have aux_sym_9157 := aux_le_lem_1167 g1.2 w'.1.2.1
    have aux_sym_3991 := aux_le_lem_1167 w'.1.2 g1.2.1
    exact ⟨((a.l.fld_256 g b.r _ _ w'.1.1).2.2.2.1 (aux_sym_2832.aux_sym_2974 b.𝔲 y.1) ((ad b y aux_sym_3389).1.aux_sym_9307 a.l)).2.2.2.1.2 (by omega),
      aux_lem_11270 x₀ w'.1.2 (aux_lem_4423 (aux_lem_32166 w'.1.2.1)) (by omega), by omega⟩
  · obtain ⟨N, n1, aux_sym_6544⟩ := (aux_sym_4494 g b.r b.B).1 _ _ (hx₁ j).1
    obtain ⟨N₁, h1⟩ := aux_le_lem_6466 a g b.r N c
    obtain ⟨N₂, h2⟩ := aux_le_lem_8964 x₀ aux_sym_3763 aux_sym_9828 b.B.E N c
    obtain ⟨𝒩, f1, f2⟩ := aux_lem_11821 (𝔲 := b.𝔲) (B := b.B) a x₀ aux_sym_8424 aux_sym_3555 aux_sym_4494 (a.b.aux_sym_9596 g b.r M c₀ 𝒯 hg) M0 (N + N₁ + N₂)
    have h_step_35111 : {j : J | j.1 ∈ 𝒩 ×ˢ Set.Iic (finrank ℂ (aux_sym_9078.aux_sym_3628 (g + b.r)) + finrank ℝ (aux_sym_3583 b.B.E.n ℝ))}.Finite :=
      (f1.prod (Set.finite_Iic _)).preimage Subtype.val_injective.injOn
    refine ⟨h_step_35111.toFinset, ?_⟩
    rintro p p' ⟨hp, hp', x, u, x', v, w, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654⟩ id
    obtain ⟨n, l, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ : ∃ n l, j.1.2 < n ∧ AuxStruct77 b.𝔲 n l x ∧ aux_sym_1601 l (N + N₁ + N₂) := by
      rcases (inv ⟨_, _, aux_sym_993 j, b.B.up (h j)⟩ p' hp' x' v).2.2.2.2.2 c id with i | i
      · obtain ⟨𝔪, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362⟩ := h1 _ _ _ _ _ _ _ b.𝒟.symm (aux_sym_993 j).symm (s1 j) g2 (s2 j x g1).1 g1.1 w.2.1 w.2.2.1 aux_sym_8244 n1 i
        exact ⟨_, (𝔪, j.1.1.2), by dsimp only; omega, ⟨⟨m1, g1.2⟩, aux_sym_1112, aux_sym_9946, aux_sym_10718, rfl⟩, aux_sym_2832.aux_lem_21235 aux_sym_8362 (by omega),
          aux_sym_6544.imp fun _ q => ⟨by omega, q.2⟩⟩
      · obtain ⟨V, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := h2 _ _ _ _ g1.2 aux_sym_10718 w.2.2.2.1 w.2.2.2.2 aux_sym_6544 i
        exact ⟨_, (j.1.1.1, V), by dsimp only; omega, ⟨⟨g1.1, m1⟩, g2, aux_sym_8244, aux_sym_1112, rfl⟩, aux_sym_2832.aux_lem_21235 n1 (by omega),
          aux_sym_3185.imp fun _ q => ⟨by omega, q.2⟩⟩
    obtain ⟨l', m1, z, aux_sym_1112, aux_sym_9946⟩ := f2 n l x (inv b p hp x u).1 aux_sym_5555 aux_sym_3657
    exact ⟨⟨(l', n), z, aux_sym_9946⟩, h_step_35111.mem_toFinset.2 ⟨m1, aux_sym_9946.2.2.2.2.ge.trans (add_le_add (Submodule.finrank_le _)
      ((Nat.div_le_self _ _).trans (Submodule.finrank_le _)))⟩, aux_sym_5336, aux_sym_5504 ⟨(l', n), z, aux_sym_9946⟩ p hp z
        (aux_lem_19605 a (Set.singleton_subset_iff.2 hp) (aux_subset_lem_64 (Set.singleton_subset_iff.2 u) aux_sym_1112)) aux_sym_9946⟩
end AuxNs1671
