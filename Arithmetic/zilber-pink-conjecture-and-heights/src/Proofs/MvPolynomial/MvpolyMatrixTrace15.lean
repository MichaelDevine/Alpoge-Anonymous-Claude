import Proofs.Scheme.SchemeIntermediateFieldNumberFieldLe4
import Proofs.Scheme.SchemeMvpolyMatrixSubset
import Proofs.Scheme.SchemeMvpolyMatrixEq5

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_220
open aux_sym_9078 Matrix Complex MvPolynomial AuxNs893 AuxNs893.aux_sym_220
open aux_sym_3620 (aux_sym_6058 E aux_sym_8248 Le aux_eq_lem_9873 aux_le_lem_7464 aux_le_lem_9176 aux_le_lem_6896 aux_sym_8093 aux_sym_10407)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g n M : ℕ}

def aux_sym_151 (o : aux_sym_6554 (n + 1)) : aux_sym_6554 (n + 1) := if aux_sym_317 o 0 = 1 then some ⟨(0, 0), le_rfl⟩ else none
def aux_sym_7117 (o : aux_sym_6554 (n + 1)) (j : Fin n) : aux_sym_6554 (n + 1) := if aux_sym_317 o j.succ = 1 then some ⟨(j.succ, j.succ), le_rfl⟩ else none
theorem aux_eq_zero_lem_355 (o : aux_sym_6554 (n + 1)) : aux_sym_317 (aux_sym_151 o) 0 = aux_sym_317 o 0 ∧ ∀ j : Fin n, aux_sym_317 (aux_sym_151 o) j.succ = 0 := by
  unfold aux_sym_151
  split_ifs with h
  · exact ⟨by rw [h]; simp [aux_sym_317], fun j => by simp [aux_sym_317]⟩
  · exact ⟨((aux_sym_3385 o 0).resolve_right h).symm, fun _ => rfl⟩
theorem aux_eq_lem_4418 (aux_sym_8407 : aux_sym_10729) {T : aux_sym_3628 (g + (n + 1))} (h : T ∈ aux_sym_10858 g (n + 1)) (o : aux_sym_6554 (n + 1)) (c : aux_sym_6119 g M) :
    co M T (aux_sym_151 o, c) = aux_sym_347 M (aux_sym_358 T) (fun i => aux_sym_4028 T i 0 * aux_sym_317 o 0) c * aux_sym_2758 (aux_sym_220.aux_sym_255 o 0 0 * aux_sym_9323 T 0 0) := by
  rw [aux_sym_2649 aux_sym_8407 h]
  congr 2
  · funext i; simp [mulVec, dotProduct, Fin.sum_univ_succ, (aux_eq_zero_lem_355 o).1, (aux_eq_zero_lem_355 o).2]
  · simp [aux_sym_6144, aux_sym_220.aux_sym_255, trace, mul_apply, Fin.sum_univ_succ, (aux_eq_zero_lem_355 o).1, (aux_eq_zero_lem_355 o).2]
theorem prod_eq_of_complex_lem_21 (H : AuxNs165) (aux_sym_8407 : aux_sym_10729) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (v : aux_sym_6975 g → ℝ) {y : Fin n → ℂ} (hy : ∀ j, y j ≠ 0) (t : ℂ)
    (o : aux_sym_6554 (n + 1)) (c : aux_sym_6119 g M) : co M (aux_sym_283 τ (aux_sym_3836 n v) (aux_sym_6360 y + t • single 0 0 1)) (o, c) =
      aux_sym_347 M τ (fun i => v i * aux_sym_317 o 0) c * aux_sym_2758 (aux_sym_220.aux_sym_255 o 0 0 * t) * ∏ j, if aux_sym_317 o j.succ = 1 then y j else 1 := by
  rw [aux_sym_2649 aux_sym_8407 (H.aux_sym_208 hτ _ (of_complex_lem_309 y t)), H.aux_eq_lem_6941 hτ _ (of_complex_lem_309 y t), H.aux_eq_lem_12786 hτ _ (of_complex_lem_309 y t),
    H.aux_eq_lem_5798 hτ _ (of_complex_lem_309 y t), prod_eq_of_complex_lem_20 (α := fun j => if aux_sym_317 o j.succ = 1 then 1 else 0) (fun j => by
      rcases aux_sym_3385 o j.succ with h | h <;> simp [aux_sym_220.aux_sym_255, h]) hy, mul_assoc]
  congr 2
  · funext i; simp [mulVec, dotProduct, aux_sym_3836, Fin.sum_univ_succ]
  · simp only [pow_ite, pow_one, pow_zero]
theorem eq_of_complex_lem_714 (p : complexDef_126 g n) (t : ℂ) : matrixComplexLogDef p t = aux_sym_178 p + aux_sym_119 g n t := by
  have : (diagonal (Fin.cons t fun j => log (p.2.2 j) / (Real.pi * I)) : aux_sym_3628 (n + 1)) = aux_sym_6360 p.2.2 + t • single 0 0 1 := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [aux_sym_6360, diagonal_apply, single_apply, (Fin.succ_ne_zero _).symm]
  simp only [matrixComplexLogDef, this]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;> simp [aux_sym_178, aux_sym_119, aux_sym_161, aux_sym_3836]
theorem eq_of_complex_lem_488 (H : AuxNs165) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (v : aux_sym_6975 g → ℝ) (y : Fin n → ℂ) (t : ℂ) :
    aux_sym_178 (τ, aux_sym_5201 τ v, y) + aux_sym_119 g n t = aux_sym_283 τ (aux_sym_3836 n v) (aux_sym_6360 y + (aux_decl_318 τ v + t) • single 0 0 1) := by
  rw [eq_of_complex_lem_151, aux_sym_119, ← H.aux_eq_lem_15556 hτ _ (of_complex_lem_309 y _), add_assoc, ← add_smul]
theorem aux_lem_31916 {κ ι : Type} [Fintype ι] (x : κ → ℂ) (a : κ) (f : ι → κ) :
    aux_sym_6281 x (Finsupp.single a 1 + ∑ j, Finsupp.single (f j) 1) = x a * ∏ j, x (f j) := by
  rw [eq_of_complex_lem_1104, sum_eq_lem_648]; simp [aux_sym_6281]
def auxDef_148 (g n M : ℕ) (β β' : aux_sym_3063 g (n + 1) M →₀ ℕ) : Prop := β.degree = n + 1 ∧ β'.degree = n + 1 ∧
  ∀ p ∈ aux_decl g n, ∀ t, aux_sym_6281 (co M (aux_sym_178 p + aux_sym_119 g n t)) β = aux_sym_6281 (co M (aux_sym_178 p + aux_sym_119 g n t)) β'
theorem aux_sym_10810 (H : AuxNs165) (aux_sym_2324 : matrixSubgroupComplexDef_3) (aux_sym_8407 : aux_sym_10729) {T : aux_sym_3628 (g + (n + 1))} (h : T ∈ aux_sym_10858 g (n + 1)) (off : ∀ o, ∃ c, co M T (o, c) ≠ 0)
    (hb : ∀ β β', auxDef_148 g n M β β' → aux_sym_6281 (co M T) β = aux_sym_6281 (co M T) β') :
    ∃ p ∈ aux_decl g n, ∃ t, co M T = co M (aux_sym_178 p + aux_sym_119 g n t) := by
  obtain ⟨c₀, h₀⟩ := off none
  have key : ∀ o c, co M T (o, c) = co M T (aux_sym_151 o, c) * ∏ j : Fin n, if aux_sym_317 o j.succ = 1 then
      co M T (some ⟨(j.succ, j.succ), le_rfl⟩, c₀) / co M T (none, c₀) else 1 := fun o c => by
    have := hb (Finsupp.single (o, c) 1 + ∑ _j : Fin n, Finsupp.single (none, c₀) 1)
      (Finsupp.single (aux_sym_151 o, c) 1 + ∑ j, Finsupp.single (aux_sym_7117 o j, c₀) 1) ⟨by simp [add_comm], by simp [add_comm],
        fun p hp t => by
          obtain ⟨τ, hτ, v, y, hy, rfl⟩ := aux_ne_zero_lem_99 aux_sym_2324 hp
          rw [aux_lem_31916, aux_lem_31916, eq_of_complex_lem_488 H hτ, prod_eq_of_complex_lem_21 H aux_sym_8407 hτ v hy _ o, prod_eq_of_complex_lem_21 H aux_sym_8407 hτ v hy _ (aux_sym_151 o), mul_assoc _ (∏ _, _),
            mul_assoc _ (∏ _, _), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          simp only [aux_sym_220.aux_sym_255, of_apply, (aux_eq_zero_lem_355 o).1, (aux_eq_zero_lem_355 o).2, zero_ne_one, if_false, one_mul]
          refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
          unfold aux_sym_7117
          split_ifs
          · rw [of_complex_lem_673 H aux_sym_8407 hτ v hy, mul_comm]
          · rw [one_mul]⟩
    rw [aux_lem_31916, aux_lem_31916] at this
    rw [eq_div_of_mul_eq (Finset.prod_ne_zero_iff.2 fun _ _ => h₀) this, mul_div_assoc, ← Finset.prod_div_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    unfold aux_sym_7117
    split_ifs
    exacts [rfl, div_self h₀]
  have hy : ∀ j : Fin n, co M T (some ⟨(j.succ, j.succ), le_rfl⟩, c₀) / co M T (none, c₀) ≠ 0 := fun j z => by
    obtain ⟨c, hc⟩ := off (some ⟨(j.succ, j.succ), le_rfl⟩)
    exact hc (by rw [key, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [z]; simp [aux_sym_317]), mul_zero])
  refine ⟨(aux_sym_358 T, aux_sym_5201 (aux_sym_358 T) fun i => aux_sym_4028 T i 0, _), ⟨h.2, hy⟩, aux_sym_9323 T 0 0 - aux_decl_318 (aux_sym_358 T) fun i => aux_sym_4028 T i 0,
    funext fun x => ?_⟩
  rw [eq_of_complex_lem_488 H (τ := aux_sym_358 T) h.2, add_sub_cancel, prod_eq_of_complex_lem_21 H aux_sym_8407 (τ := aux_sym_358 T) h.2 _ hy _ x.1 x.2, ← aux_eq_lem_4418 aux_sym_8407 h, ← key]

def auxDef_3514 : Prop := ∀ g M, AuxNs34 6 g M → ∀ r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → Nonempty (AuxNs462 g r M 𝔲)
theorem aux_sym_1250 (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (b : aux_sym_10213) (aux_sym_10622 : complexDef_390) (go : auxDef_9242) (sp : auxDef_10148) (mu' : auxDef_3514) (z : auxDef_2178) :
    mvpolySubgroupComplexDef_10 := by
  intro g n M hM hd Γ hN V aux_sym_3048
  have H : AuxNs165 := ⟨G.f.fld_1768, G.f.fld_1605, l.aux_sym_1008, l.fld_164, l.fld_558, l.aux_sym_8447⟩
  have aux_sym_2324 := aux_lem_14128 G.f.fld_1768
  have us := aux_sym_9922 G.f l.aux_sym_1008 l.fld_164 l.fld_558 l.aux_sym_8447 l.fld_1691 l.fld_664 l.fld_2166 l.fld_1393 l.fld_2917 b.hB1 b.aux_sym_9596
  have lv := aux_lem_22754 hM hd
  have aux_sym_6523 : AuxNs34 6 g M := lv.mono (by norm_num) le_rfl
  have aux_sym_1573 := (go g M aux_sym_6523).good
  have aux_sym_9404 := b.aux_sym_9596 g (n + 1) M _ _ aux_sym_1573
  obtain ⟨⟨h_step_53088, md'⟩, -⟩ := b.aux_sym_4840 g (n + 1) M _ _ aux_sym_1573
  obtain ⟨D₀, e, d1, d2⟩ := aux_lem_26175 l.fld_1691 aux_sym_9404 md'
  obtain ⟨D⟩ := mu' g M aux_sym_6523 (n + 1) (aux_sym_1326 n) aux_mem_lem_51
  have s1 := sp g M aux_sym_6523 _ _ D
  obtain ⟨P, hP⟩ := (l.fld_164 g (n + 1)).2.1
  obtain ⟨aux_sym_4538, -⟩ := eq_of_scheme_subgroup_lem G.f l.aux_sym_1008 l.fld_164 l.fld_558 l.aux_sym_8447 l.fld_1691 l.fld_664 l.fld_2226 k.fld_2122 b.hB1 b.aux_sym_9596 b.aux_sym_4840 b.aux_sym_10487 aux_sym_10622 aux_sym_1573 hM
    dvd_rfl D₀ (sp g M aux_sym_6523 _ _ D₀) (Γ := P) (fun γ => (hP γ).1) fun γ h _ => (hP γ).2 h
  obtain ⟨e1, e2⟩ := eq_of_complex_lem_759 aux_sym_4538 D₀.aux_sym_1043
  have aux_sym_4919 := (eq_of_complex_lem_789 aux_sym_4538 D₀.aux_sym_1043).2.1 (G.f.fld_2746 _ _ _ _ _ _ _ _ _ D₀.model (sp g M aux_sym_6523 _ _ D₀)).1
  obtain ⟨c1, aux_sym_7769⟩ := subset_of_scheme_subgroup_lem H aux_sym_2324 l.fld_1691 G.f l.fld_664 k.fld_2122 b.hB1 b.aux_sym_9596 b.aux_sym_10487 aux_sym_10622 us
    (aux_lem_15998 H G.f.fld_245 G.f.fld_1586 l.fld_1691 b.hB1 b.aux_sym_9596 aux_sym_2324) aux_sym_1573 hM dvd_rfl D s1 hN V aux_sym_3048
  obtain ⟨-, 𝔶, aux_sym_6522, v1, v2, v3, -⟩ := us g n M _ _ aux_sym_1573 D
  have sY : D.aux_sym_1043 (up (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 (aux_decl g n)) := ⟨𝔶, aux_sym_6522, v1, v2, v3⟩
  have aux_sym_10448 := fun p (h : p ∈ aux_decl g n) => (aux_sym_3387 H aux_sym_2324 h).1
  have c2 := aux_lem_20289 (s1.sub _ sY).1.1 c1
  have st : ∀ W, F.aux_sym_223 (aux_sym_10858 g (n + 1)) D.aux_sym_4243 W → ∀ p ∈ aux_decl g n, ∀ t, aux_sym_178 p + aux_sym_119 g n t ∈ W ↔ aux_sym_178 p ∈ W :=
    fun W c p hp t => aux_lem_14402 c (aux_sym_10448 p hp) (aux_sym_2460 H (aux_sym_10448 p hp) t)
      ((aux_iff_lem_1136 H l.fld_1691 D (aux_sym_10448 p hp) (aux_sym_2460 H (aux_sym_10448 p hp) t)).2 ⟨1, one_mem _, t, (aux_sym_324 _).symm⟩)
  simp only [intermediateFieldNumberFieldMvpolyDef_16, subgroupDef_49, mvpolyComplexEvalDef_8, subgroupDef_6, eq_of_complex_lem_714]
  refine ⟨⟨{Q | (∃ j, Q.IsHomogeneous j) ∧ ∀ T ∈ up (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 V, eval (co M T) Q = 0}, fun Q h => h.1,
    fun p hp t => ?_⟩, ?_⟩
  · rw [← aux_lem_25174 aux_sym_10448 c1 hp, ← st _ c2 p hp t]
    refine ⟨fun h Q x => x.2 _ h, fun h => by_contra fun x => ?_⟩
    obtain ⟨_, ⟨j, Q, aux_sym_1323, -, rfl⟩, aux_sym_1492, aux_sym_4257⟩ := ne_zero_of_complex_lem_74 ((aux_sym_9434 b aux_sym_1573).1 c2).1 (aux_sym_2460 H (aux_sym_10448 p hp) t) x
    exact aux_sym_4257 (h Q ⟨⟨j, aux_sym_1323⟩, aux_sym_1492⟩)
  rintro δ Dg aux_sym_4554 h0 ⟨K, _, 𝒢, aux_sym_5336, aux_sym_5555, aux_sym_10544⟩
  have am : ∀ (x : aux_sym_3063 g (n + 1) M → ℂ) β β', aeval x (monomial β (1 : K) - monomial β' 1) = 0 ↔ aux_sym_6281 x β = aux_sym_6281 x β' :=
    fun x β β' => by simp only [map_sub, aeval_monomial, map_one, one_mul, sub_eq_zero, aux_sym_6281]
  have aux_sym_3657 : ∀ Q ∈ 𝒢 ∪ {Q | ∃ β β', auxDef_148 g n M β β' ∧ Q = monomial β 1 - monomial β' 1},
      (∃ j ≤ δ + n + 1, Q.IsHomogeneous j) ∧ ∀ m, Height.logHeight₁ (Q.coeff m) ≤ aux_sym_4554 * Module.finrank ℚ K := by
    rintro Q (h | ⟨β, β', x, rfl⟩)
    · exact ⟨(aux_sym_5555 Q h).1.imp fun j y => ⟨by omega, y.2⟩, (aux_sym_5555 Q h).2⟩
    · refine ⟨⟨n + 1, by omega, (isHomogeneous_monomial _ x.1).sub (isHomogeneous_monomial _ x.2.1)⟩, fun m =>
        le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ _)⟩
      classical
      simp only [coeff_sub, coeff_monomial]
      split_ifs <;> simp
  obtain ⟨ω, ⟨n1, aux_sym_6544, -⟩, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := le_of_intermediate_field_number_field_lem_8 z lv D₀ e d1 d2 h0 aux_sym_5336 aux_sym_3657 (Z := up (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 V) (by
    rw [aux_sym_1975 H aux_sym_2324 l.fld_1691 aux_sym_9404 D (aux_sym_840 aux_sym_3048)]
    refine Set.Subset.antisymm ?_ fun T h => ?_
    · rintro _ ⟨γ, a, _, ⟨p, hp, t, rfl⟩, rfl⟩
      have m := aux_sym_2460 H (aux_sym_10448 p (aux_sym_840 aux_sym_3048 hp)) t
      refine ⟨H.aux_sym_7798 ((aux_sym_9404.mem γ).1 a).1 m, fun Q h => ?_⟩
      obtain ⟨j, -, y⟩ := (aux_sym_3657 Q h).1
      refine aeval_eq_zero_of_mvpoly_complex_lem_5 y (((aux_sym_9404.mem γ).1 a).2 _ m) ?_
      rcases h with h | ⟨β, β', x, rfl⟩
      exacts [(aux_sym_10544 p (aux_sym_840 aux_sym_3048 hp) t).1 hp Q h, (am _ _ _).2 (x.2.2 p (aux_sym_840 aux_sym_3048 hp) t)]
    · obtain ⟨p, hp, t, x⟩ := aux_sym_10810 H aux_sym_2324 b.hB1 h.1 (aux_sym_9404.off T h.1).2 fun β β' x => (am _ _ _).1 (h.2 _ (Or.inr ⟨β, β', x, rfl⟩))
      obtain ⟨γ, a, y⟩ := aux_sym_9404.sep _ (aux_sym_2460 H (aux_sym_10448 p hp) t) T h.1 (x ▸ aux_sym_10057 _)
      exact ⟨γ, a, _, ⟨p, (aux_sym_10544 p hp t).2 fun Q q => x ▸ h.2 Q (Or.inl q), t, rfl⟩, y⟩)
  rw [e2] at aux_sym_3055 aux_sym_2416 aux_sym_9490
  have of := fun W => eq_of_scheme_lem_344 G l k b aux_sym_1573 s1 aux_sym_4919 c2 (W := W)
  have sub : {W | aux_sym_2832.auxDef_1201 (aux_decl g n) (subgroupComplexFinsetDef Γ n) (submoduleSubgroupComplexDef Γ) V W} ⊆ (fun W' => aux_decl_443 (subgroupDef_53 Γ)
      {p ∈ aux_decl g n | aux_sym_178 p ∈ W'}) '' _ := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := aux_sym_7769 W o; ⟨W', (of W' x).1, y.symm⟩
  refine ⟨(aux_sym_3055.image _).subset sub, le_trans (by
    exact_mod_cast ((Set.ncard_le_ncard sub (aux_sym_3055.image _)).trans (Set.ncard_image_le aux_sym_3055)).trans aux_sym_2416) n1, fun W o => ?_⟩
  obtain ⟨⟨W', x1, -, aux_sym_9616⟩, aux_sym_647⟩ := aux_sym_7769 W o
  refine ⟨fun c => ?_, ?_⟩
  · obtain ⟨j, Q, p1, p2, aux_sym_838, aux_sym_2364⟩ := mvpoly_complex_ne_zero_lem_42 (x := fun T => co M T ∘ c) (aux_sym_3055.subset (Set.sep_subset _ fun W' =>
      F.dim (aux_sym_10858 g (n + 1)) (F.aux_sym_4243 (co M)) W' = aux_sym_2832.dim (aux_decl g n) (subgroupComplexFinsetDef Γ n) W + 1))
      ((Set.ncard_le_ncard (Set.sep_subset _ _) aux_sym_3055).trans aux_sym_2416) fun W' h => by
        have := (aux_sym_9490 W' h.1).1
        rw [e1, h.2] at this
        exact this c
    refine ⟨j, Q, le_trans (by exact_mod_cast p1) aux_sym_6544, p2, aux_sym_838, fun p hp t => ?_⟩
    obtain ⟨W', aux_sym_2778, y2, h_step_28263⟩ := aux_sym_647 p hp
    exact aux_sym_2364 _ ⟨W', ⟨(of W' aux_sym_2778).1, (aux_eq_lem_2194 G l k b aux_sym_1573 aux_sym_2778.1).2.trans (congrArg (· + 1) h_step_28263)⟩,
      (st W' aux_sym_2778.1.1 p (aux_sym_840 o.1.1 hp) t).2 y2⟩
  · obtain ⟨_, aux_sym_2778, 𝔥, T, y2, h_step_28263, rfl⟩ := (aux_sym_9490 W' (of W' x1).1).2
    rw [(of W' x1).2] at aux_sym_2778
    have cS := (s1.sub _ aux_sym_2778.1.1).1.1
    have aux_sym_9215 := aux_eq_lem_127 aux_sym_10448 cS (aux_sym_2778.2 ⟨sY, x1.2.1.trans fun _ ⟨a, p, hp, x⟩ => ⟨a, p, aux_sym_840 aux_sym_3048 hp, x⟩⟩)
    refine ⟨_, aux_sym_9616 _ ⟨fun _ h => h.1, aux_sym_9215.symm ▸ aux_sym_2778.1.1⟩ (aux_sym_9215.symm ▸ aux_sym_2778), 𝔥, ω, n1, h_step_28263, congrArg _ (Set.ext fun p =>
      and_congr_right fun hp => ?_)⟩
    rw [← st _ cS p hp 0, ← (((l.fld_1691 g _).2.2 T y2.1).2.2.1 𝔥 y2).2]
    refine ⟨fun ⟨γ, a, T', x, y⟩ => ⟨T', x, y ▸ ((aux_sym_9404.mem γ).1 a).2 T' x.1⟩, fun ⟨T', x, y⟩ => ?_⟩
    obtain ⟨γ, a, w⟩ := aux_sym_9404.sep T' x.1 _ (aux_sym_2460 H (aux_sym_10448 p hp) 0) y
    exact ⟨γ, a, T', x, w⟩
end aux_sym_2832.aux_sym_220
