module

public import Proofs.Measure.MeasureMatrixTendstoLt
public import Proofs.Measure.MeasureIntegralFilterExists
import Proofs.Measure.MeasureMatrixTendstoLe
import Proofs.Measure.MeasureMatrixEventuallyLe
import Proofs.Measure.MeasureIntegrableIntegralLe8

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs2098
open aux_sym_279
variable {A : aux_sym_279} {σ : AuxNs4239} {d : AuxNs273 A} (R : (aux_sym_376 d σ).Real)

theorem tendsto_nhds_lem_7 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.AuxNs457 (S J)) :
    R.C.AuxNs94 (R.U (aux_sym_60 S h)) ∧ Tendsto (fun J => aux_sym_3844.aux_sym_6360 (S J)) σ.𝒰 (𝓝 (R.C.aux_sym_332 (R.U (aux_sym_60 S h)))) :=
  ⟨aux_lem_5845 R h, aux_eq_lem_9965 R h ▸ tendsto_nhds_lem_231 S⟩
theorem le_of_tendsto_nhds_lem_2 {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.AuxNs457 (S J)) (h' : ∀ J, A.AuxNs457 (S' J))
    (e : Tendsto (fun J => AuxStruct315.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) : R.U (aux_sym_60 S h) ≤ R.U (aux_sym_60 S' h') :=
  (eq_of_tendsto_nhds_lem_14 R h h' e).ge.trans (R.mono (aux_le_lem_37 _ _ fun _ => inf_le_right))
theorem aux_sym_475 {l : AuxNs2098 A σ} (h : l.AuxNs6333) (l' : AuxNs2098 A σ) :
    ∃ l'' : AuxNs2098 A σ, l''.AuxNs6333 ∧ R.U l'' = R.U l ⊔ R.U l' :=
  ⟨aux_decl_306 l l', h.mono (aux_le_lem_6672 l l'), aux_eq_lem_4849 R l l'⟩
theorem aux_sym_1234 {l l' : AuxNs2098 A σ} (h : l.AuxNs6333) (h' : l'.AuxNs6333) :
    ∃ l'' : AuxNs2098 A σ, l''.AuxNs6333 ∧ R.U l'' = R.U l ⊓ R.U l' :=
  ⟨aux_decl_243 l l', h.aux_decl_243 h', aux_eq_lem_13985 R h h'⟩
theorem AuxNs6333.aux_sym_76 {l : AuxNs2098 A σ} (h : l.AuxNs6333) (ϑ : ℝ) : (aux_sym_76 ϑ l).AuxNs6333 := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ - ϑ, (aux_le_lem_8669 o (by linarith)).trans ((aux_sym_9039 (-φ) ϑ o).2.trans (aux_sym_449 ϑ hφ))⟩
theorem AuxNs6333.aux_sym_192 {l : AuxNs2098 A σ} (h : l.AuxNs6333) (g : ℕ → aux_sym_4202 aux_sym_247) : (aux_sym_192 g l).AuxNs6333 := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, aux_sym_4827 (A := A) (σ := σ) g ▸ aux_le_lem_6549 g hφ⟩

def aux_decl_252 : Set R.C.X := {x | ∃ l : AuxNs2098 A σ, l.AuxNs6333 ∧ x.pt.1 = R.U l}
private theorem aux_sym_940 : R.C.AuxNs99 {n | ∃ l : AuxNs2098 A σ, l.AuxNs6333 ∧ n = R.U l} where
  mem := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).1
  bdd := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).2.1
  sup := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', -, rfl⟩; exact (aux_sym_475 R h l').imp fun _ e => ⟨e.1, e.2.symm⟩
  inf := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', h', rfl⟩; exact (aux_sym_1234 R h h').imp fun _ e => ⟨e.1, e.2.symm⟩
  aux_sym_9569 := by rintro _ ⟨l, h, rfl⟩ ϑ; exact ⟨_, h.aux_sym_76 (-ϑ), (neg_neg ϑ ▸ R.aux_sym_6494 (-ϑ) l :).symm⟩
  ne := ⟨_, o, aux_lem_23278, rfl⟩
theorem aux_lem_7471 : AuxNs2133 (closure (aux_decl_252 R)) := (aux_sym_940 R).aux_mem_lem_1577
theorem aux_eq_zero_lem_1394 {x : R.C.X} (hx : x ∈ closure (aux_decl_252 R)) (h0 : R.C.toAuxStruct262.aux_sym_10069 x.pt.1 = 0) :
    x ∈ closure {x' ∈ aux_decl_252 R | R.C.toAuxStruct262.aux_sym_10069 x'.pt.1 = 0} :=
  (aux_sym_940 R).aux_eq_zero_lem_1394 hx h0

variable {𝔏 : Type} [aux_sym_7861 𝔏] (𝔘 : aux_sym_7861.AuxNs398 σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
include 𝔘 in
theorem aux_eq_lem_14888 : aux_sym_127 𝔏 = 1 := by
  rw [aux_sym_127, ← 𝔘.aux_sym_3237]
  exact tendsto_nhds_unique (𝔘.tendsto_nhds_lem_153 ⊤) (tendsto_const_nhds.congr fun _ => A.mass.symm)
theorem aux_eq_lem_10231 (S : 𝔏) : ∃ S' : ℕ → A.M.Sub Unit, (∀ J, A.AuxNs457 (S' J)) ∧ 𝔘.cls S' = S := by
  obtain ⟨S₀, rfl⟩ := 𝔘.surj S
  choose S' word aux_sym_3679 using fun J : ℕ => A.dense Unit (S₀ J) (1 / ((J : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨S', word, (AuxStruct315.aux_eq_lem_553 (tendsto_nhds_unique (𝔘.tendsto_nhds_lem_300 S₀ S') ?_)).symm⟩
  exact squeeze_zero (fun _ => AuxStruct315.aux_le_lem_7355 _ _) (fun J => (aux_sym_3679 J).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left σ.le)
theorem aux_eq_lem_10353 : ∃ aux_sym_2528 : 𝔏 →o R.C.Sub Unit, (∀ S, R.C.AuxNs94 (aux_sym_2528 S)) ∧ (∀ S, R.C.aux_sym_332 (aux_sym_2528 S) = val S) ∧
    ∀ S (h : ∀ J, A.AuxNs457 (S J)), aux_sym_2528 (𝔘.cls S) = R.U (aux_sym_60 S h) := by
  choose rep word cls using aux_eq_lem_10231 𝔘
  refine ⟨⟨fun S => R.U (aux_sym_60 (rep S) (word S)), fun S S' le => ?_⟩, fun S => (tendsto_nhds_lem_7 R _ _).1, fun S => ?_,
    fun S h => le_antisymm ?_ ?_⟩
  · exact le_of_tendsto_nhds_lem_2 R _ _ (𝔘.tendsto_nhds_iff_lem_5.1 (by rwa [cls, cls]))
  · exact (tendsto_nhds_unique (tendsto_nhds_lem_7 R _ (word S)).2 (𝔘.tendsto_nhds_lem_153 (rep S))).trans (congrArg val (cls S))
  · exact le_of_tendsto_nhds_lem_2 R _ _ (𝔘.tendsto_nhds_iff_lem_5.1 (cls _).le)
  · exact le_of_tendsto_nhds_lem_2 R _ _ (𝔘.tendsto_nhds_iff_lem_5.1 (cls _).ge)
def auxDef_11357 : aux_sym_9762 𝔏 := aux_sym_9762.auxDef_4783 R.C (aux_eq_lem_14888 𝔘) (aux_eq_lem_10353 R 𝔘).choose (aux_eq_lem_10353 R 𝔘).choose_spec.1
  (aux_eq_lem_10353 R 𝔘).choose_spec.2.1
private theorem aux_eq_lem_8887 (β : ℝ) (S : 𝔏) : ∃ l, R.C.aux_sym_9569 (-β) ((auxDef_11357 R 𝔘).aux_sym_2528 S) = R.U l := by
  obtain ⟨S, h, rfl⟩ := aux_eq_lem_10231 𝔘 S
  exact ⟨aux_sym_76 β (aux_sym_60 S h), (congrArg (R.C.aux_sym_9569 (-β)) ((aux_eq_lem_10353 R 𝔘).choose_spec.2.2 S h)).trans (R.aux_sym_6494 β _).symm⟩
private theorem aux_mem_lem_1935 {y : aux_sym_6440 𝔏} (hy : (Set.range y.step).Finite) {r : ℝ} (hr : y.AuxNs381 r) :
    (auxDef_11357 R 𝔘).fld_2693 y ∈ closure (aux_decl_252 R) := by
  have lub := (auxDef_11357 R 𝔘).fld_791 y hy
  have low : R.U (aux_sym_76 (-r) o) ≤ ((auxDef_11357 R 𝔘).fld_2693 y).pt.1 := by
    refine le_of_eq_of_le ?_ (lub.1 ⟨-r, rfl⟩)
    simp only [hr.low _ le_rfl, aux_sym_9762.aux_eq_lem_9487]
    exact (R.aux_sym_6494 (-r) o).trans (congrArg _ R.fld_718)
  refine (aux_sym_940 R).aux_lem_88 (φ := r) (lub.2 ?_) ⟨_, ⟨_, aux_lem_23278.aux_sym_76 _, rfl⟩, low⟩ fun b hb => lub.2 ?_
  · rintro _ ⟨β, rfl⟩
    rcases le_or_gt β r with h | h
    · have pure := (auxDef_11357 R 𝔘).pure (y.step β)
      exact ((aux_sym_223.aux_sym_4375 _ pure.1 aux_sym_223.aux_mem_lem_932).2 (pure.2.1.trans_eq (aux_sym_223.aux_eq_lem_16223 _))).trans
        (aux_sym_223.aux_sym_9837 (neg_le_neg h) aux_sym_223.aux_mem_lem_932)
    · simp only [hr.high _ h, aux_sym_9762.aux_eq_lem_7196, aux_sym_223.aux_eq_lem_13946]
      exact bot_le
  · rintro _ ⟨β, rfl⟩
    obtain ⟨l, e⟩ := aux_eq_lem_8887 R 𝔘 β (y.step β)
    obtain ⟨l', h', e'⟩ := aux_sym_475 R (aux_lem_23278.aux_sym_76 (-r)) l
    exact (e.le.trans (le_sup_right.trans e'.ge)).trans
      (hb _ ⟨l', h', rfl⟩ (e'.le.trans (sup_le low (e.ge.trans (lub.1 ⟨β, rfl⟩)))))
theorem aux_mem_lem_61 (y : aux_sym_6440 𝔏) : (auxDef_11357 R 𝔘).fld_2693 y ∈ closure (aux_decl_252 R) := by
  have dense : y ∈ closure {y : aux_sym_6440 𝔏 | (auxDef_11357 R 𝔘).fld_2693 y ∈ closure (aux_decl_252 R)} :=
    Metric.mem_closure_iff.2 fun ε hε =>
      let ⟨y', _, fin, hr, aux_sym_3679⟩ := y.dist_lt_lem hε
      ⟨y', aux_mem_lem_1935 R 𝔘 fin hr, aux_sym_3679⟩
  exact (isClosed_closure.preimage (auxDef_11357 R 𝔘).continuous_fld).closure_subset dense
def aux_sym_195 : aux_sym_9762 𝔏 :=
  { auxDef_11357 R 𝔘 with
    B := closure (aux_decl_252 R), aux_sym_571 := aux_lem_7471 R, aux_sym_7501 := aux_mem_lem_61 R 𝔘 }
theorem aux_eq_lem_8129 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.AuxNs457 (S J)) : (aux_sym_195 R 𝔘).aux_sym_2528 (𝔘.cls S) = R.U (aux_sym_60 S h) :=
  (aux_eq_lem_10353 R 𝔘).choose_spec.2.2 S h

private theorem aux_eq_lem_13178 (g : ℕ → aux_sym_4202 aux_sym_247) : ∃ γ₀ : 𝔏 →o 𝔏,
    (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧ (∀ S, val (γ₀ S) = val S) ∧
      γ₀ ⊤ = ⊤ ∧ ∀ S S', γ₀ (S ⊓ S') = γ₀ S ⊓ γ₀ S' := by
  have aux_sym_6360 : ∀ J (S : A.M.Sub Unit), val ((A.act.hom (g J)).app Unit S : A.M.Sub Unit) = val S :=
    fun J => A.fld_1840 (g J) Unit
  obtain ⟨γ₀, cls, -⟩ := 𝔘.aux_lem_12589 𝔘 (fun J S => (A.act.hom (g J)).app Unit S) 1
    (.of_forall fun J => ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by rw [aux_sym_6360, aux_sym_6360, one_mul]⟩)
  refine ⟨γ₀, cls, fun S => ?_, ?_, fun S S' => ?_⟩
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [cls, 𝔘.fld_534, aux_sym_6360]
  · rw [← 𝔘.aux_sym_3237, cls]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).aux_eq_lem_15408)
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    obtain ⟨S', rfl⟩ := 𝔘.surj S'
    rw [← InfHomClass.map_inf, cls, cls, cls, ← InfHomClass.map_inf]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).aux_eq_lem_2067 _ _)

theorem aux_eq_lem_2706 (a : R.C.AuxStruct247 (ℕ → aux_sym_4202 aux_sym_247)) (ha : ∀ g l, a.app g (R.U l) = R.U (aux_sym_192 g l)) (g : ℕ → aux_sym_4202 aux_sym_247) :
    ∃ (γ₀ : 𝔏 → 𝔏) (γ : aux_sym_6440 𝔏 → aux_sym_6440 𝔏), (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
      (∀ y β, (γ y).step β = γ₀ (y.step β)) ∧ Isometry γ ∧
      ∀ y n, (aux_sym_195 R 𝔘).aux_sym_344 (γ y) = a.aux_decl_812 g ((aux_sym_195 R 𝔘).aux_sym_344 y) ∧
        (aux_sym_195 R 𝔘).b (γ y) (a.aux_decl_812 g n) = (aux_sym_195 R 𝔘).b y n := by
  obtain ⟨γ₀, cls, aux_sym_6589, ht, hi⟩ := aux_eq_lem_13178 𝔘 g
  have iso : Isometry (aux_sym_6440.aux_decl_211 γ₀ aux_sym_6589 ht) := .of_dist_eq (aux_sym_6440.dist_eq_lem_38 γ₀ aux_sym_6589 ht hi)
  have aux_sym_2528 : ∀ S, (aux_sym_195 R 𝔘).aux_sym_2528 (γ₀ S) = a.app g ((aux_sym_195 R 𝔘).aux_sym_2528 S) := fun S => by
    obtain ⟨S, h, rfl⟩ := aux_eq_lem_10231 𝔘 S
    rw [cls, aux_eq_lem_8129 R 𝔘 S h, aux_eq_lem_8129 R 𝔘 _ fun J => aux_lem_15512 _ (h J), ha, aux_lem_5827]
  refine ⟨γ₀, aux_sym_6440.aux_decl_211 γ₀ aux_sym_6589 ht, cls, fun _ _ => rfl, iso, (aux_sym_195 R 𝔘).aux_sym_7223 _ (a.aux_lem_24831 g) _
    iso.continuous (aux_sym_6440.eq_of_nnreal_lem_495 γ₀ aux_sym_6589 ht) (fun y => ?_) fun y hy => ?_⟩
  · rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_4859]
    rfl
  · have lub := (aux_sym_195 R 𝔘).fld_791 (aux_sym_6440.aux_decl_211 γ₀ aux_sym_6589 ht y)
      ((hy.image γ₀).subset (Set.range_subset_iff.2 fun β => ⟨_, ⟨β, rfl⟩, rfl⟩))
    simp only [aux_sym_6440.aux_sym_824, aux_sym_2528] at lub
    refine AuxNs423.ext (Subtype.ext (a.aux_eq_lem_13191 g (fun β => R.C.aux_sym_7336 _ _ ((aux_sym_195 R 𝔘).pure _).1)
      (R.C.fld_1412 _ ((aux_sym_195 R 𝔘).fld_2693 y).pt.2) (R.C.fld_1412 _ ((aux_sym_195 R 𝔘).fld_2693 _).pt.2) ((aux_sym_195 R 𝔘).fld_791 y hy) ?_))
    simp only [a.aux_sym_9569 g _ _ ((aux_sym_195 R 𝔘).pure _).1]
    exact lub
theorem aux_mem_lem_758 (a : R.C.AuxStruct247 (ℕ → aux_sym_4202 aux_sym_247)) (ha : ∀ g l, a.app g (R.U l) = R.U (aux_sym_192 g l)) (g : ℕ → aux_sym_4202 aux_sym_247)
    {x : R.C.X} (hx : x ∈ closure (aux_decl_252 R)) : a.aux_decl_812 g x ∈ closure (aux_decl_252 R) :=
  map_mem_closure (a.aux_lem_24831 g).continuous hx fun _ ⟨l, h, e⟩ =>
    ⟨aux_sym_192 g l, h.aux_sym_192 g, (congrArg (a.app g) e).trans (ha g l)⟩

end AuxNs2098
end aux_sym_4249
