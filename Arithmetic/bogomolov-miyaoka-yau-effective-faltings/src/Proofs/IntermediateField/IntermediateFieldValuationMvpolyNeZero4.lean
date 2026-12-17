import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEqZero3
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace AuxNs4316

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem aux_sym_9800 {ι : Type} [Fintype ι] [Infinite L] (Q : Finset (ι → L)) (hQ : 0 ∉ Q) :
    ∃ l : ι → L, ∀ z ∈ Q, l ⬝ᵥ z ≠ 0 := by
  classical
  let f : Q → Module.Dual L (ι → L) := fun z =>
    { toFun := fun l => l ⬝ᵥ z.1
      map_add' := fun x y => add_dotProduct x y z.1
      map_smul' := fun c x => by simp [smul_dotProduct] }
  obtain ⟨x, hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f (fun z => by
    have hz : z.1 ≠ 0 := fun h => hQ (h ▸ z.2)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
    exact ⟨Pi.single j 1, by simpa [f, single_dotProduct] using hj⟩)
  exact ⟨x, fun z hz => hx ⟨z, hz⟩⟩

theorem aux_sym_3108 {ι : Type} [Fintype ι] (Y : Type) [AddCommGroup Y] [Module Ω Y] (a : ι → Y)
    (ha : a ≠ 0) : ∃ z : ι → L, z ≠ 0 ∧ ∀ l : ι → L, l ⬝ᵥ z ≠ 0 →
      ∑ i, algebraMap L Ω (l i) • a i ≠ 0 := by
  classical
  let p : Submodule L (ι → L) :=
    { carrier := {l | ∑ i, algebraMap L Ω (l i) • a i = 0}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add, add_smul,
          Finset.sum_add_distrib] at *
        rw [hx, hy, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, map_mul, mul_smul] at *
        rw [← Finset.smul_sum, hx, smul_zero] }
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
  have hp : p < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h => hj ?_
    have hm : (fun k => if j = k then (1 : L) else 0) ∈ p := h ▸ Submodule.mem_top
    simpa [p, apply_ite, ite_smul] using hm
  obtain ⟨f, hf, hpf⟩ := Submodule.exists_le_ker_of_lt_top p hp
  have hfl : ∀ l : ι → L, f l = l ⬝ᵥ fun i => f fun k => if i = k then 1 else 0 :=
    fun l => by
    rw [LinearMap.pi_apply_eq_sum_univ f l]; rfl
  refine ⟨fun i => f fun k => if i = k then 1 else 0, fun h0 => hf ?_, fun l hl h => ?_⟩
  · refine LinearMap.ext fun x => ?_
    rw [hfl x, h0, dotProduct_zero, LinearMap.zero_apply]
  · exact hl ((hfl l).symm.trans (LinearMap.mem_ker.mp (hpf h)))

theorem aux_lem_21580 {p q : aux_sym_3292 L t → Prop} (h : AuxNs1717 p) (hpq : ∀ b, p b → q b) :
    AuxNs1717 q :=
  let ⟨c, hc, hp⟩ := h; ⟨c, hc, fun b hb => hpq b (hp b hb)⟩

theorem eq_of_finset_lem_229 (hM : GaloisFinrankAlgHomStruct L t) (F : Finset Ω) (hF : ∀ x ∈ F, x ≠ 0) :
    AuxNs1717 (fun b : aux_sym_3292 L t => ∀ x ∈ F, b.1 x = 1) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun b _ x hx => by simp at hx⟩
  | insert y F hy ih =>
    obtain ⟨c, hc, hp⟩ := hM.both _ _ ⟨y, hF y (Finset.mem_insert_self y F), fun b hb => hb⟩
      (ih fun x hx => hF x (Finset.mem_insert_of_mem hx))
    exact ⟨c, hc, fun b hb x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (hp b hb).1
      · exact (hp b hb).2 x hx⟩

theorem aux_le_lem_3347 (b : aux_sym_3292 L t) (c : L) : b.1 (algebraMap L Ω c) ≤ 1 := by
  by_cases h : c = 0
  · rw [h, map_zero, map_zero]; exact zero_le_one
  · rw [b.2.1 c h]

theorem aux_lem_504 (b : aux_sym_3292 L t) {ι : Type} [Fintype ι] (a : ι → Ω) (l : ι → L) :
    b.1 (∑ i, algebraMap L Ω (l i) * a i) ≤ Finset.univ.sup fun i => b.1 (a i) :=
  b.1.map_sum_le fun i _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (aux_le_lem_3347 b (l i))).trans
      (Finset.le_sup (f := fun i => b.1 (a i)) (Finset.mem_univ i))

theorem alg_hom_ne_of_nnreal_lem (b : aux_sym_3292 L t) (A B : Ω) (M : ℝ≥0) (hA : b.1 A ≤ M) (hB : b.1 B ≤ M)
    (h : b.1 A = M ∨ b.1 B = M) :
    {c : L | b.1 (A + algebraMap L Ω c * B) ≠ M}.Subsingleton := by
  have hle : ∀ c : L, b.1 (algebraMap L Ω c * B) ≤ b.1 B := fun c => by
    rw [map_mul]; exact mul_le_of_le_one_left zero_le (aux_le_lem_3347 b c)
  have hlt : ∀ c : L, b.1 (A + algebraMap L Ω c * B) ≠ M →
      b.1 (A + algebraMap L Ω c * B) < M := fun c hc =>
    lt_of_le_of_ne ((b.1.map_add _ _).trans (max_le hA ((hle c).trans hB))) hc
  intro c hc c' hc'
  by_contra aux_sym_8036
  have h_step_2064 : b.1 B < M := by
    have e : A + algebraMap L Ω c * B - (A + algebraMap L Ω c' * B) =
        algebraMap L Ω (c - c') * B := by rw [map_sub]; ring
    have h1 := b.1.map_sub (A + algebraMap L Ω c * B) (A + algebraMap L Ω c' * B)
    rw [e, map_mul, b.2.1 _ (sub_ne_zero.mpr aux_sym_8036), one_mul] at h1
    exact lt_of_le_of_lt h1 (max_lt (hlt c hc) (hlt c' hc'))
  have h_step_32240 : b.1 A = M := h.resolve_right (ne_of_lt h_step_2064)
  apply hc
  rw [b.1.map_add_eq_of_lt_left (by rw [h_step_32240]; exact lt_of_le_of_lt (hle c) h_step_2064), h_step_32240]

theorem aux_lem_8555 (hM : GaloisFinrankAlgHomStruct L t) {ι : Type} [Fintype ι] (a : ι → Ω) (ha : a ≠ 0)
    (b : aux_sym_3292 L t) : ∃ z : ι → L, z ≠ 0 ∧ ∀ l : ι → L, l ⬝ᵥ z ≠ 0 →
      b.1 (∑ i, algebraMap L Ω (l i) * a i) = Finset.univ.sup fun i => b.1 (a i) := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
  obtain ⟨k, -, hk⟩ :=
    Finset.univ.exists_max_image (fun i => b.1 (a i)) ⟨j, Finset.mem_univ j⟩
  have hak : a k ≠ 0 := by
    intro h; apply hj
    have := hk j (Finset.mem_univ j); rw [h, map_zero] at this
    exact (Valuation.zero_iff _).mp (le_antisymm this zero_le)
  have hsup : (Finset.univ.sup fun i => b.1 (a i)) = b.1 (a k) :=
    le_antisymm (Finset.sup_le fun i hi => hk i hi)
      (Finset.le_sup (f := fun i => b.1 (a i)) (Finset.mem_univ k))
  have hx : ∀ i, b.1 (a i / a k) ≤ 1 := fun i => by
    rw [Valuation.map_div]; exact div_le_one_of_le₀ (hk i (Finset.mem_univ i)) zero_le
  choose z hz using fun i => hM.residue b (a i / a k) (hx i)
  refine ⟨z, fun h0 => ?_, fun l hl => ?_⟩
  · have := hz k
    rw [div_self hak, congrFun h0 k, Pi.zero_apply, map_zero, sub_zero, map_one] at this
    exact lt_irrefl _ this
  · rw [hsup]
    have e2 : ∑ i, algebraMap L Ω (l i) * (a i / a k - algebraMap L Ω (z i)) =
        ∑ i, algebraMap L Ω (l i) * (a i / a k) - algebraMap L Ω (l ⬝ᵥ z) := by
      simp only [mul_sub, Finset.sum_sub_distrib, dotProduct, map_sum, map_mul]
    have e : ∑ i, algebraMap L Ω (l i) * a i = a k * (algebraMap L Ω (l ⬝ᵥ z) +
        ∑ i, algebraMap L Ω (l i) * (a i / a k - algebraMap L Ω (z i))) := by
      rw [e2]
      calc ∑ i, algebraMap L Ω (l i) * a i
            = a k * ∑ i, algebraMap L Ω (l i) * (a i / a k) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; field_simp
        _ = _ := by ring
    have hV : b.1 (∑ i, algebraMap L Ω (l i) * (a i / a k - algebraMap L Ω (z i))) < 1 :=
      b.1.map_sum_lt one_ne_zero fun i _ => by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (aux_le_lem_3347 b (l i))) (hz i)
    rw [e, map_mul, b.1.map_add_eq_of_lt_left (by rw [b.2.1 _ hl]; exact hV), b.2.1 _ hl, mul_one]

theorem aux_lem_29707 (N : AuxNs345 L t) (x : L) : algebraMap L Ω x ∈ N.1 := by
  have := N.1.algebraMap_mem (algebraMap L L⟮t⟯ x)
  rwa [← IsScalarTower.algebraMap_apply] at this

end AuxNs4316

theorem AuxNs4316 : auxDef_4051 := by
  intro hB L Ω _ _ _ t ht ι _
  classical
  have hM : GaloisFinrankAlgHomStruct L t := hB.2.mean L Ω t ht
  have : IsAlgClosed L := ht.fld_2584
  refine ⟨fun Q hQ => AuxNs4316.aux_sym_9800 Q hQ, fun Y _ _ a ha => AuxNs4316.aux_sym_3108 Y a ha,
    fun a l₀ hs => ?_⟩
  have ha : a ≠ 0 := fun h => hs (by simp [h])
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
  have h_step_52168 : AuxNs1717 (fun b : aux_sym_3292 L t => b.1 (∑ i, algebraMap L Ω (l₀ i) * a i) =
      Finset.univ.sup fun i => b.1 (a i)) := by
    refine AuxNs4316.aux_lem_21580 (AuxNs4316.eq_of_finset_lem_229 hM
      (insert (∑ i, algebraMap L Ω (l₀ i) * a i)
      ((Finset.univ.filter fun i => a i ≠ 0).image a)) ?_) ?_
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hs
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hi).2
    · intro b hb
      have hai : ∀ i, a i ≠ 0 → b.1 (a i) = 1 := fun i hi => hb _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩))
      rw [hb _ (Finset.mem_insert_self _ _)]
      refine le_antisymm ?_ (Finset.sup_le fun i _ => ?_)
      · exact (hai j hj).symm.le.trans
          (Finset.le_sup (f := fun i => b.1 (a i)) (Finset.mem_univ j))
      · by_cases h : a i = 0
        · rw [h, map_zero]; exact zero_le
        · rw [hai i h]
  refine ⟨h_step_52168, ?_⟩
  obtain ⟨N, -, h_step_55367, -⟩ := hM.level AuxNs345.aux_decl_417 (Finset.univ.image a)
  have h_step_33871 : ∀ i, a i ∈ N.1 := fun i => h_step_55367 _ (Finset.mem_image_of_mem a (Finset.mem_univ i))
  have hmem : ∀ l : ι → L, ∑ i, algebraMap L Ω (l i) * a i ∈ N.1 := fun l =>
    N.1.sum_mem fun i _ => N.1.mul_mem (AuxNs4316.aux_lem_29707 N _) (h_step_33871 i)
  have hsup : ∀ b b' : aux_sym_3292 L t, aux_sym_3292.aux_sym_7859 N b b' →
      (Finset.univ.sup fun i => b.1 (a i)) = Finset.univ.sup fun i => b'.1 (a i) :=
    fun b b' h => by congr 1; funext i; exact h _ (h_step_33871 i)
  obtain ⟨s0, hs0⟩ := hM.finite N _ h_step_52168
  choose z h_step_18726 hz using fun b => AuxNs4316.aux_lem_8555 hM a ha b
  refine ⟨s0.image z, fun h0 => ?_, fun l₁ hl₁ p hp => ?_⟩
  · obtain ⟨b, -, hb⟩ := Finset.mem_image.mp h0
    exact h_step_18726 b hb
  have h_step_20624 : ∀ b : aux_sym_3292 L t,
      b.1 (∑ i, algebraMap L Ω (l₀ i) * a i) = (Finset.univ.sup fun i => b.1 (a i)) ∨
      b.1 (∑ i, algebraMap L Ω (l₁ i) * a i) = Finset.univ.sup fun i => b.1 (a i) :=
    fun b => by
    rcases hs0 b with hg | ⟨b', hb', h_step_44515⟩
    · exact Or.inl hg
    · refine Or.inr ?_
      rw [h_step_44515 _ (hmem l₁), hsup b b' h_step_44515]
      exact hz b' l₁ (hl₁ _ (Finset.mem_image_of_mem z hb'))
  have aux_sym_4200 : ∀ c : L, ∑ i, algebraMap L Ω (l₀ i + c * l₁ i) * a i =
      ∑ i, algebraMap L Ω (l₀ i) * a i +
        algebraMap L Ω c * ∑ i, algebraMap L Ω (l₁ i) * a i :=
    fun c => by
      simp only [map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  obtain ⟨s1, hs1⟩ := hM.finite N p hp
  refine Set.Finite.subset ((s1 : Set (aux_sym_3292 L t)).toFinite.biUnion fun b _ =>
    (AuxNs4316.alg_hom_ne_of_nnreal_lem b _ _ _ (AuxNs4316.aux_lem_504 b a l₀) (AuxNs4316.aux_lem_504 b a l₁) (h_step_20624 b)).finite) ?_
  rintro c ⟨b, hnp, h_step_21078⟩
  rcases hs1 b with hpb | ⟨b'', h_step_30975, h_step_44515⟩
  · exact absurd hpb hnp
  · refine Set.mem_biUnion (Finset.mem_coe.mpr h_step_30975) ?_
    show b''.1 _ ≠ _
    rw [← aux_sym_4200 c, ← h_step_44515 _ (hmem _), ← hsup b b'' h_step_44515]
    exact h_step_21078

end aux_sym_5167.AuxNs6225.AuxNs4727
