import Proofs.General.AuxDefs37
import Proofs.Measure.MeasureIntermediateFieldNumberField10

noncomputable section
namespace aux_sym_5167.AuxNs2369.aux_sym_126.AuxNs36
open Polynomial IntermediateField KaehlerDifferential NumberField Height aux_sym_7962

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {T g : K} {W : ValuationSubring K} {q : k[X]}

theorem aux_lt_lem_831 (h : W.valuation (T * g) < 1) : W.valuation T < 1 ∨ W.valuation g < 1 := by
  by_contra! c
  exact h.not_ge (map_mul W.valuation T g ▸ one_le_mul c.1 c.2)

theorem aux_lem_6728 (hW : Over k W) (h : T ∈ W) (hq : q ≠ 0) (l : W.valuation (aeval T q) < 1) :
    ∃ r, Irreducible r ∧ r ∣ q ∧ W.valuation (aeval T r) < 1 := by
  induction q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hq rfl).elim
  | unit u hu =>
    obtain ⟨s, hs⟩ := hu.exists_left_inv
    have := aux_lt_lem_1035 (aux_sym_8037 hW h s) l
    rw [← map_mul, hs, map_one, map_one] at this
    exact this.false.elim
  | mul a i ha hi ih =>
    refine (aux_lt_lem_831 (map_mul (aeval T) i a ▸ l)).elim (fun l => ⟨i, hi, dvd_mul_right _ _, l⟩) fun l => ?_
    obtain ⟨r, hr, d, l⟩ := ih ha l
    exact ⟨r, hr, d.mul_left _, l⟩

theorem alg_hom_lt_lem_16 (hW : Over k W) {a c : k} (h : W.valuation (g - algebraMap k K a) < 1)
    (h' : W.valuation (T - algebraMap k K c) < 1) (m : ℕ) :
    W.valuation (g * T ^ m - algebraMap k K (a * c ^ m)) < 1 := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    convert W.valuation.map_add_lt (aux_lt_lem_1035 (aux_mem_lem_1699 hW h') ih) (aux_lt_lem_1035 (hW (a * c ^ m)) h') using 2
    simp only [map_mul, map_pow]; ring

theorem aux_lt_lem_919 (hg : k⟮T⟯ = ⊤) (hW : Over k W) {m : ℕ} (hm : 0 < m) {c d : K}
    (inj : Function.Injective fun s : K => s • aux_decl_196 k m (D k K T)) (l : W.valuation g < 1) (hc : c ∈ W) (e : T = g * c)
    (aux_sym_7311 : D k K g = d • D k K T) : ¬ W.valuation d < 1 := fun ld => by
  obtain ⟨d', hd', h_step_19130⟩ := aux_lem_32321 hg hW (e ▸ mul_mem ((W.valuation_le_one_iff _).1 l.le) hc) hc
  have h : D k K T = (d' * g + c * d) • D k K T := by
    conv_lhs => rw [e, Derivation.leibniz, aux_sym_7311, h_step_19130, smul_smul, smul_smul, ← add_smul, mul_comm g]
  have h2 : (d' * g + c * d) ^ m = 1 := inj (by dsimp only; rw [← aux_eq_lem_3543, ← h, one_smul])
  have := pow_lt_one' (W.valuation.map_add_lt (aux_lt_lem_1035 hd' l) (aux_lt_lem_1035 hc ld)) hm.ne'
  rw [← map_pow, h2, map_one] at this
  exact this.false

theorem aux_eq_lem_1872 (hW : Over k W) (l : W.valuation T < 1) {n N : ℕ} {β : Fin n → k} {a : k}
    (e : g * aeval T (den β ^ N) = aeval T q) (h : W.valuation (g - algebraMap k K a) < 1) : q.coeff 0 = a := by
  have := aux_sym_8031 (a := 0) (q := q - den β ^ N * C a) hW (by simpa using l) (by
    rw [map_sub, map_mul, ← e, aeval_C, mul_comm, ← mul_sub]
    exact aux_lt_lem_1035 (aux_sym_8037 hW ((W.valuation_le_one_iff _).1 l.le) _) h)
  simpa [den, eval_prod, sub_eq_zero, coeff_zero_eq_eval_zero] using this

theorem aux_sym_5582 (h : k⟮g⟯ = ⊤) {S : IntermediateField k K} (m : g ∈ S) : S = ⊤ :=
  eq_top_iff.2 (h ▸ adjoin_simple_le_iff.2 m)

end

variable (b : AuxNs409.AuxStruct43) {F : Type} [Field F]
include b

theorem aux_iff_lem_1986 (C : AuxNs2369 F) : ∃ e : C.X ≃ {W : ValuationSubring C.field // Over F W},
    (∀ y f, f ∈ (e y).1 ↔ f ∈ aux_sym_5398 y) ∧ (∀ y f, AuxNs4283 y f ↔ (e y).1.valuation f < 1) ∧
    (∀ x : C.AuxStruct13, (e x.aux_decl_415).1 ∈ aux_sym_7738 F C.field) ∧ Function.Injective (AuxStruct13.aux_decl_415 (C := C)) ∧
      ∀ (y : C.X), ∀ u ∉ aux_sym_5398 y, Transcendental F u := by
  obtain ⟨-, e, he⟩ := b.aux_sym_9771 F C
  obtain ⟨e', aux_sym_7719⟩ := b.aux_sym_10606 F C
  have h (x : C.AuxStruct13) : (e x.aux_decl_415).1 = e' x := ValuationSubring.toSubring_injective ((he _).1.trans (aux_sym_7719 x).symm)
  refine ⟨e, fun y f => (he y).1 ▸ Iff.rfl, fun y => (b.aux_sym_597 F C y _ (he y).1).1, fun x => h x ▸ (e' x).2,
    fun x x' c => e'.injective (Subtype.ext (by rw [← h, ← h, c])), fun y u hu a => hu ?_⟩
  obtain ⟨c, rfl⟩ := b.aux_sym_1334 F C u a
  exact (he y).1 ▸ (e y).2 c

theorem mem_of_poly_aeval_lem_4 {P : Pair F} {u : P.C.field} {f : F[X]} (h : P.polyAevalDef_25 u f) {z : P.C.X}
    (l : AuxNs4283 z (aeval u f)) : z ∈ P.Δ := by
  obtain ⟨e, -, aux_sym_6589, -⟩ := aux_iff_lem_1986 b P.C
  obtain ⟨hg, -, m, hf⟩ := h
  simp only [aux_sym_6589] at hf l
  have hz := mem_of_poly_lem_15 (e z).2 m l
  obtain ⟨r, hr, ⟨s, hs⟩, aux_sym_8942⟩ := aux_lem_6728 (e z).2 hz m.ne_zero l
  have : ¬ f ∣ s := fun d => hr.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_right
    (right_ne_zero_of_mul (hs ▸ m.ne_zero))).1 (by rwa [← hs, one_mul])))
  simp only [hf, not_forall] at this
  obtain ⟨y, hy, ly⟩ := this
  have aux_sym_4565 := (hf f).1 dvd_rfl y hy
  have hu := mem_of_poly_lem_15 (e y).2 m aux_sym_4565
  replace aux_sym_4565 := (aux_lt_lem_831 (by rwa [hs, map_mul] at aux_sym_4565)).resolve_right ly
  exact e.injective (Subtype.ext (le_antisymm (aux_le_lem_94 hg (e y).2 hu (e z).2 hz hr aux_sym_4565 aux_sym_8942)
    (aux_le_lem_94 hg (e z).2 hz (e y).2 hu hr aux_sym_8942 aux_sym_4565))) ▸ hy

theorem of_number_field_alg_hom_lem_8 (M : AuxNs5246.auxDef_5085) [NumberField F] {C : AuxNs2369 F} {x : C.AuxStruct13} {n m : ℕ} {y : Fin n → C.X}
    {U : C.field} {α : Fin n → F} {i j : Fin n} (hα : α j ≠ α i) (hm : 0 < m) (hU : F⟮U⟯ = ⊤)
    (hx : U ∉ aux_sym_5398 x.aux_decl_415) (hy : ∀ l, AuxNs4283 (y l) (U - algebraMap F _ (α l))) :
    AuxNs785 x (Set.range y) m (m * diffHeight_2 α) := by
  obtain ⟨e, he, aux_sym_6589, hp, -, ht⟩ := aux_iff_lem_1986 b C
  intro t s a s' a' par hs hs' fin
  have hW := (e x.aux_decl_415).2
  have h0 : U - algebraMap F _ (α i) ∉ (e x.aux_decl_415).1 := fun c => hx ((he _ _).1 (by simpa using add_mem c (hW (α i))))
  have h1 : U - algebraMap F _ (α i) ≠ 0 := fun c => h0 (c ▸ zero_mem _)
  have h_step_48776 := aux_lem_23400 h0
  have hT : Transcendental F (U - algebraMap F _ (α i))⁻¹ := fun c =>
    ht _ _ (mt (he _ _).2 h0) (IsAlgebraic.inv_iff.1 c)
  have hg : F⟮(U - algebraMap F _ (α i))⁻¹⟯ = ⊤ := aux_sym_5582 hU (by
    simpa using add_mem (inv_mem (mem_adjoin_simple_self F (U - algebraMap F _ (α i))⁻¹))
      (_root_.algebraMap_mem _ (α i)))
  have hβ (l) : aeval (U - algebraMap F _ (α i))⁻¹ (1 - .C (α l - α i) * .X : F[X]) =
      (U - algebraMap F _ (α i))⁻¹ * (U - algebraMap F _ (α l)) := by
    simp only [map_sub, map_one, map_mul, aeval_C, aeval_X]; field_simp; ring
  generalize (U - algebraMap F _ (α i))⁻¹ = T at h_step_48776 hT hg hβ
  have aux_sym_4469 := (ValuationSubring.valuation_le_one_iff _ _).1 h_step_48776.le
  obtain ⟨inj, mass⟩ := (b.aux_sym_5158 F C m).2 T hT
  have lt := (aux_sym_6589 _ _).1 ((par t).2 ⟨1, one_mem _, (mul_one t).symm⟩)
  obtain ⟨d, hd, aux_sym_7311⟩ := aux_lem_32321 hg hW aux_sym_4469 ((ValuationSubring.valuation_le_one_iff _ _).1 lt.le)
  obtain ⟨ε, hε⟩ := (hp x).2 d hd
  have ε0 : ε ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc, aux_sym_4538⟩ := (par T).1 ((aux_sym_6589 _ _).2 h_step_48776)
    exact aux_lt_lem_919 hg hW hm inj.1 lt ((he _ _).2 hc) aux_sym_4538 aux_sym_7311 (by simpa using hε)
  have eq (s : C.field) : s • aux_decl_196 F m (D F _ t) = (s * d ^ m) • aux_decl_196 F m (D F _ T) := by
    rw [aux_sym_7311, aux_eq_lem_3543, mul_smul]
  have key {s a} (h : AuxNs6166 x (Set.range y) m t s a) : ∃ (p : F[X]) (N : ℕ),
      s * d ^ m * aeval T (den (fun l => α l - α i) ^ N) = aeval T p ∧ p.coeff 0 = a * ε ^ m := by
    obtain ⟨p, N, aux_sym_2⟩ := aux_lem_5412 (g := s * d ^ m) (q := den fun l => α l - α i) hT hg fun W hW aux_sym_5687 => by
      obtain ⟨z, hz⟩ := e.surjective ⟨W, hW⟩
      obtain rfl : (e z).1 = W := congrArg _ hz
      by_cases c : z ∈ Set.range y
      · obtain ⟨l, rfl⟩ := c
        rw [den, ← Finset.prod_erase_mul _ _ (Finset.mem_univ l), map_mul, hβ]
        exact .inr (aux_lt_lem_1035 (aux_sym_8037 hW aux_sym_5687 _) (aux_lt_lem_1035 aux_sym_5687 ((aux_sym_6589 _ _).1 (hy l))))
      · have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h.1 z) c
        obtain ⟨c, hc, aux_sym_4538⟩ := aux_lem_25460 hg hW aux_sym_5687
          (by rwa [show ((e z).1 : Set C.field) = aux_sym_5398 z from Set.ext (he z)])
        exact .inl (inj.1 ((eq s).symm.trans aux_sym_4538) ▸ hc)
    exact ⟨p, N, aux_sym_2, aux_eq_lem_1872 hW h_step_48776 aux_sym_2 (alg_hom_lt_lem_16 hW ((aux_sym_6589 _ _).1 h.2.1) hε m)⟩
  refine (aux_lem_504 (x := fun p : Fin n × Fin n => ε⁻¹ * (α p.1 - α p.2))
    (fun c => mul_ne_zero (inv_ne_zero ε0) (sub_ne_zero.2 hα) (congrFun c (j, i)))
    (fun v => ⟨(hs v).1.2.2, i_sup_le_lem_16 hα ε0 v.1 fun R hR le => ?_⟩)
    (fun v => ⟨(hs' v).1.2.2, i_sup_le_lem_16 hα ε0 v.1 fun R hR le => ?_⟩) fin).trans_eq
    (congrArg _ (logHeight_smul_eq_logHeight _ (inv_ne_zero ε0)))
  · obtain ⟨p, N, aux_sym_2, e0⟩ := key (hs v).1
    rw [← e0]
    refine (v.norm_embedding_eq _).symm.trans_le (le_of_ring_hom_complex_lem_3 M hT hg v.embedding hm hR
      (fun l => (v.norm_embedding_eq _).trans_le (le l)) aux_sym_2 ?_)
    rw [← b.fld_464, mass _ _ _ _ hm (eq _).symm]
    exact (hs v).2 _ v.mk_embedding
  · obtain ⟨p, N, aux_sym_2, e0⟩ := key (hs' v).1
    rw [← e0]
    exact aux_le_lem_5090 hT hg v.add_le hR le aux_sym_2 inj.1 (by rw [← eq]; exact (hs' v).2)

end aux_sym_5167.AuxNs2369.aux_sym_126.AuxNs36
