import Proofs.Measure.MeasureMvpolyTrace
import Proofs.MvPolynomial.MvpolyPrimeEqZero
import Proofs.MvPolynomial.MvpolySubmoduleLinIndepEq
import Proofs.Submodule.SubmoduleFinsetFinsuppEqZero

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_4249.aux_sym_3844 aux_sym_4249.AuxStruct26
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_sym_7328 AuxNs34 aux_sym_4076 AuxNs3239 AuxStruct337 AuxStruct92 aux_sym_5591 aux_sym_2167 aux_sym_10603)
open aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4409 (aux_sym_6965 aux_eq_lem_4240 aux_eq_zero_lem_22
  aux_eq_zero_lem_2064 aux_le_lem_8313 submoduleDef_3 aux_lem_29027 aux_eq_lem_9894)
open aux_sym_4249.AuxNs4096.aux_sym_9450 (aux_sym_87 aux_sym_384 AuxStruct4 wittDef_21 aux_sym_10383 aux_decl_372 aux_sym_5845 Lift aux_sym_2433 submoduleDef_61 aux_sym_8248 val)

section logCardDef_5
variable {K : Type} [Field K] {N : aux_sym_3844.{0} K} {B : Type}

private def auxDef_10728 (p D : ℕ) (d : B → ℕ) : B → ℕ := fun β => d β / p ^ D

private theorem aux_eq_lem_15274 {p : ℕ} (hp : 0 < p) (D : ℕ) (d s : B → ℕ) :
    auxDef_10728 p D (d + p ^ D • s) = auxDef_10728 p D d + s :=
  funext fun β => by
    simp only [auxDef_10728, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Nat.add_mul_div_left _ _ (pow_pos hp D)

open Classical in
private theorem finsupp_sum_mem_lem_2 (p : ℕ) (G : AuxNs3239 N (B → ℕ)) (D : ℕ) (H : Set (B → ℕ)) :
    ((Finsupp.mapDomain (auxDef_10728 p D) G.π).sum fun t f => if t ∈ H then f else 0) =
      G.aux_sym_297 (auxDef_10728 p D ⁻¹' H) := by
  rw [Finsupp.sum_mapDomain_index (h := fun t f => if t ∈ H then f else 0) (fun _ => by simp)
    fun _ _ _ => by split_ifs <;> simp]
  rfl

open Classical in
private theorem sum_eq_lem_249 {α M : Type} [AddCommMonoid M] (v : α →₀ M) (a : α) :
    (v.sum fun i f => if i ∈ ({a} : Set α) then f else 0) = v a := by
  rw [Finsupp.sum, Finset.sum_eq_single a]
  · simp
  · exact fun j _ hj => by simp [hj]
  · exact fun ha => by simp [Finsupp.notMem_support_iff.1 ha]

private theorem finsupp_eq_lem_87 (p : ℕ) (G : AuxNs3239 N (B → ℕ)) (D : ℕ) (t : B → ℕ) :
    Finsupp.mapDomain (auxDef_10728 p D) G.π t = G.aux_sym_297 (auxDef_10728 p D ⁻¹' {t}) := by
  rw [← finsupp_sum_mem_lem_2]
  classical
  convert (sum_eq_lem_249 _ t).symm

private def finsuppDef_30 (p : ℕ) (G : AuxNs3239 N (B → ℕ)) (D : ℕ) : AuxNs3239 N (B → ℕ) where
  π := Finsupp.mapDomain (auxDef_10728 p D) G.π
  idem t := by rw [finsupp_eq_lem_87, G.aux_eq_lem_1168, Set.inter_self]
  aux_sym_8686 t t' h := by
    rw [finsupp_eq_lem_87, finsupp_eq_lem_87, G.aux_eq_lem_1168, ← Set.preimage_inter,
      (Set.singleton_inter_eq_empty (a := t) (s := {t'})).2 (by simpa using h), Set.preimage_empty,
      aux_sym_6965]
  total := by
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
    exact G.total

private theorem aux_eq_lem_3412 (p : ℕ) (G : AuxNs3239 N (B → ℕ)) (D : ℕ) (t : B → ℕ) :
    (finsuppDef_30 p G D).π t = G.aux_sym_297 (auxDef_10728 p D ⁻¹' {t}) :=
  finsupp_eq_lem_87 p G D t

private theorem aux_eq_lem_11422 (p : ℕ) (G : AuxNs3239 N (B → ℕ)) (D : ℕ) (H : Set (B → ℕ)) :
    (finsuppDef_30 p G D).aux_sym_60 H = G.aux_sym_60 (auxDef_10728 p D ⁻¹' H) := by
  change Sub.linearMapDef_4 ((finsuppDef_30 p G D).aux_sym_297 H) ⊤ = Sub.linearMapDef_4 (G.aux_sym_297 _) ⊤
  rw [← finsupp_sum_mem_lem_2]
  rfl

private theorem aux_le_lem_9109 {ι : Type} {G : AuxNs3239 N ι} {S : N.Sub Unit} (h : G.AuxNs427 S)
    (s : Set ι) : S.linearMapDef_4 (G.aux_sym_297 s) ≤ S := by
  classical
  unfold AuxNs3239.aux_sym_297 Finsupp.sum
  refine Finset.sum_induction _ (fun f => S.linearMapDef_4 f ≤ S)
    (fun f g hf hg => (Sub.aux_le_lem_6401 f g S).trans (sup_le hf hg))
    ((Sub.aux_sym_7480 S).trans_le bot_le)
    fun i _ => ?_
  dsimp only
  split_ifs
  · exact h i
  · exact (Sub.aux_sym_7480 S).trans_le bot_le

private theorem aux_lem_20071 {p D : ℕ} {G : AuxNs3239 N (B → ℕ)} {S : N.Sub Unit} (h : G.AuxNs427 S) :
    (finsuppDef_30 p G D).AuxNs427 S :=
  fun t => by rw [aux_eq_lem_3412]; exact aux_le_lem_9109 h _

private theorem aux_eq_lem_13711 {p : ℕ} (hp : 0 < p) {G : AuxNs3239 N (B → ℕ)} {D : ℕ} {f : N.toAuxStruct26.subalgebraDef_25}
    {s : B → ℕ} (h : ∀ d, f * G.π d = G.π (d + p ^ D • s) * f) (t : B → ℕ) :
    f * (finsuppDef_30 p G D).π t = (finsuppDef_30 p G D).π (t + s) * f := by
  rw [aux_eq_lem_3412, aux_eq_lem_3412]
  set A := auxDef_10728 p D ⁻¹' {t}
  have mem : ∀ d, d + p ^ D • s ∈ auxDef_10728 p D ⁻¹' {t + s} ↔ d ∈ A := fun d => by
    simp only [A, Set.mem_preimage, Set.mem_singleton_iff, aux_eq_lem_15274 hp]
    exact add_left_inj s
  have split : G.aux_sym_297 A + G.aux_sym_297 Aᶜ = 1 := by
    rw [← G.aux_eq_lem_8747 disjoint_compl_right, Set.union_compl_self, G.aux_eq_lem_8234]
  calc f * G.aux_sym_297 A = G.aux_sym_297 (auxDef_10728 p D ⁻¹' {t + s}) * f * G.aux_sym_297 A :=
        (aux_eq_lem_4240 G h fun d hd => (mem d).2 hd).symm
    _ = G.aux_sym_297 (auxDef_10728 p D ⁻¹' {t + s}) * f * (G.aux_sym_297 A + G.aux_sym_297 Aᶜ) := by
        rw [mul_add, aux_eq_zero_lem_22 (s := Aᶜ) G h
          fun d (hd : d ∈ Aᶜ) hd' => hd ((mem d).1 hd'), add_zero]
    _ = _ := by rw [split, mul_one]
end logCardDef_5

section Action
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Finite ι] [DecidableEq ι] {dep : ι → ℕ}

omit [Finite ι] [DecidableEq ι] in
private theorem aux_le_lem_4549 (D : ℕ) (d : aux_sym_384 dep → ℕ) (β : aux_sym_384 dep) :
    auxDef_8919 p (auxDef_10728 p D d) β ≤ AuxNs4096.AuxNs5507.aux_sym_8177 p (aux_sym_10603 dep) D d β ∧
      AuxNs4096.AuxNs5507.aux_sym_8177 p (aux_sym_10603 dep) D d β ≤ auxDef_8919 p (auxDef_10728 p D d) β + 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 hp) D
  have hk : (1 : ℝ) ≤ (p : ℝ) ^ β.1.2 := one_le_pow₀ (by exact_mod_cast hp)
  have aux_sym_6142 : (0 : ℝ) < (p : ℝ) ^ β.1.2 := by linarith
  have e : AuxNs4096.AuxNs5507.aux_sym_8177 p (aux_sym_10603 dep) D d β = d β / (p : ℝ) ^ D / (p : ℝ) ^ β.1.2 := by
    rw [AuxNs4096.AuxNs5507.aux_sym_8177, div_div, ← pow_add]
  have lo : ((d β / p ^ D : ℕ) : ℝ) ≤ d β / (p : ℝ) ^ D := by
    rw [le_div_iff₀ hq]; exact_mod_cast Nat.div_mul_le_self (d β) (p ^ D)
  have up : d β ≤ (d β / p ^ D + 1) * p ^ D := by
    rw [add_mul, one_mul]; exact (Nat.lt_div_mul_add (pow_pos hp D)).le
  have hi : (d β : ℝ) / (p : ℝ) ^ D ≤ (d β / p ^ D : ℕ) + 1 := by
    rw [div_le_iff₀ hq]; exact_mod_cast up
  have one : 1 / (p : ℝ) ^ β.1.2 ≤ 1 := (div_le_one aux_sym_6142).2 hk
  simp only [auxDef_8919, auxDef_10728]
  rw [e]
  refine ⟨div_le_div_of_nonneg_right lo aux_sym_6142.le, ?_⟩
  calc (d β : ℝ) / (p : ℝ) ^ D / (p : ℝ) ^ β.1.2
        ≤ (((d β / p ^ D : ℕ) : ℝ) + 1) / (p : ℝ) ^ β.1.2 :=
        div_le_div_of_nonneg_right hi aux_sym_6142.le
    _ = ((d β / p ^ D : ℕ) : ℝ) / (p : ℝ) ^ β.1.2 + 1 / (p : ℝ) ^ β.1.2 := add_div _ _ _
    _ ≤ _ := by linarith

omit [Finite ι] [DecidableEq ι] in
private theorem aux_le_lem_10290 {D : ℕ} {d : aux_sym_384 dep → ℕ} {β : aux_sym_384 dep} {y r : ℝ}
    (h : |y - AuxNs4096.AuxNs5507.aux_sym_8177 p (aux_sym_10603 dep) D d β| ≤ r) :
    |y - auxDef_8919 p (auxDef_10728 p D d) β| ≤ r + 1 := by
  obtain ⟨h₁, h₂⟩ := aux_le_lem_4549 (p := p) D d β
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

omit [Finite ι] [DecidableEq ι] in
private theorem aux_le_lem_1752 {D : ℕ} {d w : aux_sym_384 dep → ℕ} {β : aux_sym_384 dep}
    (hw : w β ≤ 2 * p ^ (D + β.1.2)) :
    AuxNs4096.AuxNs5507.aux_sym_8177 p (aux_sym_10603 dep) D (d + w) β ≤
      AuxNs4096.AuxNs5507.aux_sym_8177 p (aux_sym_10603 dep) D d β + 2 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ (D + β.1.2) := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have h : (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) ≤ 2 := by
    rw [div_le_iff₀ hq]; exact_mod_cast hw
  have e : AuxNs4096.AuxNs5507.aux_sym_8177 p (aux_sym_10603 dep) D (d + w) β =
      AuxNs4096.AuxNs5507.aux_sym_8177 p (aux_sym_10603 dep) D d β + (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    simp only [AuxNs4096.AuxNs5507.aux_sym_8177, Pi.add_apply, Nat.cast_add, add_div]
  linarith

omit [DecidableEq ι] in
private theorem measurable_le_lem_3 (P : aux_sym_5591) (a : aux_sym_384 dep → ℝ) (r : ℝ) :
    MeasurableSet {ω : AuxNs34 (aux_sym_384 dep) | ∀ β, |P.y ω β - a β| ≤ r} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun β => measurableSet_le
    ((((measurable_pi_apply β).comp P.measurable_lem_156).sub_const _).abs) measurable_const

variable {N : aux_sym_3844.{0} (aux_sym_7328 p)}

omit [Finite ι] in
private theorem aux_le_lem_8277 {E : Type} [Ring E] [Algebra (aux_sym_7328 p) E] {C : aux_sym_384 dep → ℕ}
    {t : aux_sym_87 C →₀ E} {Q Q' : (aux_sym_384 dep → ℕ) → Prop} (h : ∀ w, Q w → Q' w) :
    aux_sym_2433 p (aux_sym_7328 p) t Q ≤ aux_sym_2433 p (aux_sym_7328 p) t Q' :=
  Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩

omit [Finite ι] in
private theorem aux_eq_lem_4571 (a : AuxStruct337 N (aux_sym_10603 dep)) {D : ℕ} {s : aux_sym_87 dep} {f : N.toAuxStruct26.subalgebraDef_25}
    (h : f ∈ submoduleDef_61 p (aux_sym_7328 p) D a.T s) (d : aux_sym_384 dep → ℕ) :
    f * a.G.π d = a.G.π (d + p ^ D • ⇑s) * f := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show aux_sym_8248 p I = p ^ D • (s : aux_sym_384 dep → ℕ) from funext hI]
    exact a.fld_1186 I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]

omit [Finite ι] in
private theorem aux_le_lem_1648 (a : AuxStruct337 N (aux_sym_10603 dep)) {Q : (aux_sym_384 dep → ℕ) → Prop}
    {f : N.toAuxStruct26.subalgebraDef_25} (h : f ∈ aux_sym_2433 p (aux_sym_7328 p) a.T Q) (H : Set (aux_sym_384 dep → ℕ)) :
    (a.G.aux_sym_60 H).linearMapDef_4 f ≤ a.G.aux_sym_60 {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  refine (Submodule.span_le (p := submoduleDef_3 _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact aux_le_lem_8313 _ (a.fld_1186 I) fun d hd => ⟨d, hd, _, hI, rfl⟩

omit [Finite ι] in
private theorem aux_eq_zero_lem_1815 (a : AuxStruct337 N (aux_sym_10603 dep)) {Q : (aux_sym_384 dep → ℕ) → Prop}
    (hQ : ∀ d w, Q w → a.G.π (d + w) = 0) {f : N.toAuxStruct26.subalgebraDef_25} (h : f ∈ aux_sym_2433 p (aux_sym_7328 p) a.T Q) :
    f = 0 := by
  refine (Submodule.mem_bot (aux_sym_7328 p)).1 ((Submodule.span_le (p := ⊥)).2 ?_ h)
  rintro _ ⟨I, hI, rfl⟩
  exact (Submodule.mem_bot (aux_sym_7328 p)).2
    (aux_eq_zero_lem_2064 a.G fun d => by rw [a.fld_1186, hQ d _ hI, zero_mul])

variable {Ω : aux_sym_3844.{0} (aux_sym_7328 p)} {κ : ℝ} {X : AuxStruct92 p Ω (aux_sym_10603 dep) κ} {P : aux_sym_5591} {D : ℕ} {η : ℝ}

private theorem aux_eq_zero_lem_1504 (g : FinsetSumStruct2 X P D η) (hp : P.R + P.Δ + 2 < p)
    (I : aux_sym_87 (aux_sym_4249.AuxNs4096.AuxNs5507.auxDef_1572 (aux_sym_10603 dep))) (β : aux_sym_384 dep)
    (hI : p ^ (D + β.1.2 + 1) ≤ aux_sym_8248 p I β) :
    g.a.T I = 0 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine aux_eq_zero_lem_2064 g.a.G fun d => ?_
  have zero : g.a.G.π (d + aux_sym_8248 p I) = 0 := by
    by_contra aux_sym_8036
    have top := g.L.top _ aux_sym_8036 β
    have low : (p : ℝ) ^ (D + β.1.2 + 1) ≤ ((d + aux_sym_8248 p I) β : ℕ) := by
      exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [AuxNs4096.AuxNs5507.aux_sym_8177, div_le_iff₀ (pow_pos hp0 _)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (pow_pos hp0 _)
    linarith
  rw [g.a.fld_1186, zero, zero_mul]

private theorem eq_zero_of_card_sum_lem (g : FinsetSumStruct2 X P D η)
    (hp : Fintype.card (aux_sym_384 dep) * (P.R + P.Δ + 2) < p) {f : g.N.toAuxStruct26.subalgebraDef_25}
    (h : f ∈ aux_sym_2433 p (aux_sym_7328 p) g.a.T fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)) :
    f = 0 := by
  refine aux_eq_zero_lem_1815 g.a (fun d w hw => ?_) h
  by_contra aux_sym_8036
  have up : ∑ β, AuxNs4096.AuxNs5507.aux_sym_8177 p (aux_sym_10603 dep) D (d + w) β ≤
      Fintype.card (aux_sym_384 dep) * (P.R + P.Δ + 2) := by
    calc ∑ β, AuxNs4096.AuxNs5507.aux_sym_8177 p (aux_sym_10603 dep) D (d + w) β ≤ ∑ _β : aux_sym_384 dep, (P.R + P.Δ + 2) :=
          Finset.sum_le_sum fun β _ => g.L.top _ aux_sym_8036 β
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have low : ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) ≤
      ∑ β, AuxNs4096.AuxNs5507.aux_sym_8177 p (aux_sym_10603 dep) D (d + w) β :=
    Finset.sum_le_sum fun β _ => div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_add_left (w β) (d β)) (by positivity)
  linarith

private def finsetFinsuppDef_5 (g : FinsetSumStruct2 X P D η) :
    AuxNs107 X P η (finsuppDef_30 p g.a.G D) (auxDef_8919 p) 3 where
  lift := g.L.lift
  mono := g.L.mono
  lift_inf := g.L.lift_inf
  fld_2696 := g.L.fld_2696
  length := g.L.length
  aux_sym_6678 S h := aux_lem_20071 (g.L.aux_sym_6678 S h)
  top t ht β := by
    classical
    obtain ⟨d, hd, rfl⟩ :=
      Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 ht))
    have h := g.L.top d (Finsupp.mem_support_iff.1 hd) β
    linarith [(aux_le_lem_4549 (p := p) D d β).1]
  le_lift t := by
    rw [aux_eq_lem_11422]
    refine g.a.G.aux_lem_490 fun d hd => (g.L.le_lift d).trans (g.L.mono (X.C.aux_le_lem_9417
      (P.measurable_lem_13.inter (measurable_le_lem_3 P _ _))
      (P.measurable_lem_13.inter (measurable_le_lem_3 P _ _)) (LE.le.eventuallySubset ?_)))
    rintro ω ⟨hg, hy⟩
    refine ⟨hg, fun β => ?_⟩
    have e : auxDef_10728 p D d = t := hd
    rw [← e]
    linarith [aux_le_lem_10290 (p := p) (hy β)]
  lift_le E hE := by
    rw [aux_eq_lem_11422]
    refine (g.L.lift_le E hE).trans (g.a.G.aux_le_lem_365 fun d ⟨ω, hω, hy⟩ _ => ⟨ω, hω, fun β => ?_⟩)
    linarith [aux_le_lem_10290 (p := p) (hy β)]

private theorem le_of_finset_sum_lem_9 (g : FinsetSumStruct2 X P D η) (z : aux_sym_384 dep → ℤ) (T : Finset (aux_sym_384 dep))
    {J : g.N.toAuxStruct26.subalgebraDef_25}
    (aux_sym_5952 : J ∈ aux_sym_2433 p (aux_sym_7328 p) g.a.T fun w => ∀ β ∈ T, w β ≤ 2 * p ^ (D + β.1.2))
    (t : aux_sym_384 dep → ℕ) (c : ℝ) (hc : c ≤ ∑ β ∈ T, (P.A + P.Δ - 6 - auxDef_8919 p t β)) :
    ((finsuppDef_30 p g.a.G D).aux_sym_60 {t}).linearMapDef_4 (aux_sym_2167 g.a.T (wittDef_21 p (aux_sym_7328 p) z) * J) ≤
      g.L.lift (X.Y z (aux_sym_4076 T) 0 c) := by
  rw [aux_eq_lem_11422, Sub.aux_eq_lem_2636]
  refine ((Sub.aux_lem_23800 _).monotone_l (aux_le_lem_1648 g.a aux_sym_5952 _)).trans
    (g.a.G.aux_le_lem_7720 fun d' ⟨d, hd, w, hw, hd'⟩ => ?_)
  subst hd'
  refine g.move z T (d + w) c (hc.trans (Finset.sum_le_sum fun β hβ => ?_))
  have e : auxDef_10728 p D d = t := hd
  have h₁ := aux_le_lem_1752 (p := p) (d := d) (hw β hβ)
  have h₂ := (aux_le_lem_4549 (p := p) D d β).2
  rw [← e]
  linarith

private theorem sum_lem_8 {C : Type} (w : C → ℝ) (a : C →₀ ℕ) :
    Finsupp.weight w a = ∑ γ ∈ a.support, (a γ : ℝ) * w γ := by
  simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

private theorem lt_of_finsupp_lem {β : aux_sym_384 dep} {s : aux_sym_87 dep}
    (aux_sym_8921 : ∀ l, aux_sym_10383 p (aux_sym_5845 {l}) s = aux_sym_10383 p (aux_sym_5845 {l}) (Finsupp.single β 1))
    (h_step_9743 : aux_decl_372 p (Finsupp.single β 1) < aux_decl_372 p s) :
    (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ aux_sym_10383 p 1 s = 1 / (p : ℝ) ^ β.1.2 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have pos : ∀ k : ℕ, (0 : ℝ) < (p : ℝ) ^ k := fun k => pow_pos (by linarith) k
  have single : ∀ w : aux_sym_384 dep → ℝ, Finsupp.weight w (Finsupp.single β 1) = w β := fun w => by
    simp [Finsupp.weight_apply]
  have ind : ∀ (l l' : ι), 0 ≤ aux_sym_5845 {l} l' := fun l l' => by
    simp only [aux_sym_5845]; split_ifs <;> norm_num
  have deg : ∀ l, ∑ γ ∈ s.support, (s γ : ℝ) * (aux_sym_5845 {l} γ.1.1 / (p : ℝ) ^ γ.1.2) =
      aux_sym_5845 {l} β.1.1 / (p : ℝ) ^ β.1.2 := fun l => by
    have h := aux_sym_8921 l
    rwa [aux_sym_10383, aux_sym_10383, single, sum_lem_8] at h
  have height : (β.1.2 : ℝ) / (p : ℝ) ^ β.1.2 <
      ∑ γ ∈ s.support, (s γ : ℝ) * (γ.1.2 / (p : ℝ) ^ γ.1.2) := by
    rwa [aux_decl_372, aux_decl_372, single, sum_lem_8] at h_step_9743
  have one : ∀ γ ∈ s.support, (1 : ℝ) ≤ s γ := fun γ hγ => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hγ)
  have aux_sym_8097 : ∀ γ ∈ s.support, γ.1.1 = β.1.1 := by
    intro γ hγ
    by_contra aux_sym_8036
    have h := deg γ.1.1
    have zero : aux_sym_5845 {γ.1.1} β.1.1 = 0 := by simp [aux_sym_5845, Ne.symm aux_sym_8036]
    have le := Finset.single_le_sum
      (f := fun γ' => (s γ' : ℝ) * (aux_sym_5845 {γ.1.1} γ'.1.1 / (p : ℝ) ^ γ'.1.2))
      (fun γ' _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (ind _ _) (pos _).le)) hγ
    have hpos : 0 < (s γ : ℝ) * (aux_sym_5845 {γ.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2) := by
      simp only [aux_sym_5845, Finset.mem_singleton, ↓reduceIte]
      exact mul_pos (by linarith [one γ hγ]) (div_pos one_pos (pos _))
    rw [zero, zero_div] at h
    linarith
  refine ⟨fun γ hγ => ⟨aux_sym_8097 γ hγ, ?_⟩, ?_⟩
  · by_contra hk
    rw [not_lt] at hk
    set f : aux_sym_384 dep → ℝ := fun γ' => (s γ' : ℝ) / (p : ℝ) ^ γ'.1.2 with hf
    have nonneg : ∀ γ', 0 ≤ f γ' := fun γ' => div_nonneg (Nat.cast_nonneg _) (pos _).le
    have total : ∑ γ' ∈ s.support, f γ' = 1 / (p : ℝ) ^ β.1.2 := by
      have e : ∀ γ' ∈ s.support,
          (s γ' : ℝ) * (aux_sym_5845 {β.1.1} γ'.1.1 / (p : ℝ) ^ γ'.1.2) = f γ' := by
        intro γ' h'
        have one' : aux_sym_5845 {β.1.1} γ'.1.1 = 1 := by simp [aux_sym_5845, aux_sym_8097 γ' h']
        rw [one']
        simp only [hf]
        ring
      have eβ : aux_sym_5845 {β.1.1} β.1.1 = 1 := by simp [aux_sym_5845]
      rw [← Finset.sum_congr rfl e, deg, eβ]
    have aux_sym_7269 : 1 / (p : ℝ) ^ β.1.2 ≤ f γ :=
      (one_div_le_one_div_of_le (pos _) (pow_le_pow_right₀ hp.le hk)).trans
        (div_le_div_of_nonneg_right (one γ hγ) (pos _).le)
    have split := Finset.add_sum_erase s.support f hγ
    have zero : ∀ γ' ∈ s.support.erase γ, f γ' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun γ' _ => nonneg γ').1
        (le_antisymm (by linarith) (Finset.sum_nonneg fun γ' _ => nonneg γ'))
    have h_step_26153 : f γ = 1 / (p : ℝ) ^ β.1.2 := by
      rw [Finset.sum_eq_zero zero, add_zero] at split; linarith
    have hsum : ∑ γ' ∈ s.support, (s γ' : ℝ) * (γ'.1.2 / (p : ℝ) ^ γ'.1.2) = γ.1.2 * f γ := by
      rw [← Finset.add_sum_erase _ _ hγ, Finset.sum_eq_zero fun γ' h' => ?_, add_zero]
      · simp only [hf]; ring
      · calc (s γ' : ℝ) * (γ'.1.2 / (p : ℝ) ^ γ'.1.2) = γ'.1.2 * f γ' := by simp only [hf]; ring
          _ = 0 := by rw [zero γ' h', mul_zero]
    rw [hsum, h_step_26153, mul_one_div] at height
    have : (γ.1.2 : ℝ) ≤ β.1.2 := by exact_mod_cast hk
    exact absurd height (not_lt.2 (div_le_div_of_nonneg_right this (pos _).le))
  · have := Fintype.ofFinite ι
    rw [aux_eq_lem_9894 aux_sym_8921 1, aux_sym_10383, single]
    simp

omit [Finite ι] in
private theorem aux_lem_29737 [Fintype ι] {E : Type} [Ring E] [Algebra (aux_sym_7328 p) E]
    {T : aux_sym_87 (aux_sym_4249.AuxNs4096.aux_sym_9450.auxDef_1572 dep) →₀ E} {e : (ι → ℤ) → AuxStruct4 (aux_sym_7328 p) dep}
    {ϱ : AuxStruct4 (aux_sym_7328 p) dep →ₐ[aux_sym_7328 p] E} {ν : aux_sym_384 dep → E} (hl : Lift p (aux_sym_7328 p) D T e ϱ ν) (β : aux_sym_384 dep) :
    ∃ r : aux_sym_87 dep →₀ E, ϱ (MvPolynomial.X β) = ν β + (r.sum fun _ f => f) ∧
      ∀ s, r s ∈ submoduleDef_61 p (aux_sym_7328 p) D T s ∧ (s ∈ r.support →
        (∀ l, aux_sym_10383 p (aux_sym_5845 {l}) s = aux_sym_10383 p (aux_sym_5845 {l}) (Finsupp.single β 1)) ∧
          aux_decl_372 p (Finsupp.single β 1) < aux_decl_372 p s) := by
  classical
  have h := hl.lead (Finsupp.single β 1) Finset.univ.toList (Finset.nodup_toList _)
    fun β' => Finset.mem_toList.2 (Finset.mem_univ β')
  have prod :
      (Finset.univ.toList.map fun β' => ν β' ^ (Finsupp.single β 1 : aux_sym_87 dep) β').prod = ν β := by
    rw [List.prod_map_eq_pow_single β _ fun β' aux_sym_8036 _ => by simp [Ne.symm aux_sym_8036],
      List.count_eq_one_of_mem (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ β)),
      pow_one, Finsupp.single_eq_same, pow_one]
  rw [prod, ← MvPolynomial.X] at h
  obtain ⟨r, hr, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h
  refine ⟨r, by rw [hsum]; abel, fun s => ⟨SetLike.le_def.1 (iSup_le fun _ => le_rfl) (hr s),
    fun hs => ?_⟩⟩
  by_contra aux_sym_8036
  exact Finsupp.mem_support_iff.1 hs
    ((Submodule.mem_bot (aux_sym_7328 p)).1 (SetLike.le_def.1 (iSup_le fun h => (aux_sym_8036 h).elim) (hr s)))

omit [Finite ι] in
private theorem aux_eq_lem_2705 (β : aux_sym_384 dep) : aux_sym_4076 {β} = Pi.single β 1 :=
  funext fun γ => by by_cases h : γ = β <;> simp [aux_sym_4076, h]

end Action

theorem aux_lem_22549 : primeCardDef_4 := by
  intro p _ ι _ _ dep
  obtain ⟨π, e, hd, hl⟩ := aux_sym_4249.AuxNs4096.aux_sym_9450.aux_decl_56 p dep (aux_sym_7328 p)
  refine ⟨π, e, hd, fun Ω κ X P D η hR hp g => ?_⟩
  have cut : ∀ β : aux_sym_384 dep, P.R + P.Δ + 2 < p := fun β => by
    have : (1 : ℝ) ≤ Fintype.card (aux_sym_384 dep) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨β⟩
    nlinarith
  obtain ⟨ϱ, ν, hlift⟩ := hl g.N.toAuxStruct26.subalgebraDef_25 D g.a.T g.a.rep fun I β hI =>
    aux_eq_zero_lem_1504 g (cut β) I β hI
  choose r hr using aux_lem_29737 hlift
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨{ N := g.N, G := finsuppDef_30 p g.a.G D, ϱ := ϱ, ν := ν, r := r
            generator := fun β => (hr β).1
            aux_sym_8187 := fun β t => by
              rw [← Finsupp.single_eq_pi_single]
              exact aux_eq_lem_13711 hp0 (aux_eq_lem_4571 g.a (hlift.aux_sym_9694 β)) t
            fld_1291 := fun β s t => aux_eq_lem_13711 hp0 (aux_eq_lem_4571 g.a ((hr β).2 s).1) t
            aux_sym_8281 := fun β s hs => lt_of_finsupp_lem (((hr β).2 s).2 hs).1 (((hr β).2 s).2 hs).2
            commute := fun β β' s s' =>
              ⟨aux_lem_29027 g.a.rep (hlift.aux_sym_9694 β) (hlift.aux_sym_9694 β'),
                aux_lem_29027 g.a.rep (hlift.aux_sym_9694 β) ((hr β').2 s').1,
                aux_lem_29027 g.a.rep ((hr β).2 s).1 ((hr β').2 s').1⟩
            L := finsetFinsuppDef_5 g
            point := fun z T t c hc => ?_
            last := fun β => ?_ }⟩
  · obtain ⟨J, aux_sym_5952, h_step_1806⟩ := hlift.point z
    rw [sub_eq_zero.1 (eq_zero_of_card_sum_lem g hp h_step_1806)]
    exact le_of_finset_sum_lem_9 g _ T (aux_le_lem_8277 (fun w hw β _ => hw β) aux_sym_5952) t c hc
  · obtain ⟨J, aux_sym_5952, f, aux_sym_706, hf⟩ := hlift.top β
    refine ⟨f, aux_sym_706, fun t c hc => ?_⟩
    rw [← hf, ← aux_eq_lem_2705 β]
    refine le_of_finset_sum_lem_9 g _ {β} (aux_le_lem_8277 (fun w hw β' hβ' => ?_) aux_sym_5952) t c ?_
    · rw [Finset.mem_singleton.1 hβ']; exact hw.1
    · rw [Finset.sum_singleton]; exact hc

end aux_sym_5167.AuxNs6095
