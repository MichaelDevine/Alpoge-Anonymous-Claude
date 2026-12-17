import Proofs.Valuation.ValuationDerivationMatrix6
import Proofs.Valuation.ValuationDerivationPolyLe10

noncomputable section
namespace aux_sym_5167.AuxNs1900.ValuationDerivationNs18
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900 aux_sym_5167.AuxNs1900.aux_sym_7915 aux_sym_5167.AuxNs1900.aux_sym_5576 aux_sym_5167.AuxNs1900.ValuationDerivationNs10

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem aux_lem_24280 {u : Valuation F Γ} (hu : aux_sym_9762 K u) {c : K} (hc : c ≠ 0) : u (ι c) = 1 :=
  aux_eq_lem_12113 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hc)) one_ne_zero (by rw [hu.1, aux_sym_1385])
    (by rw [hu.2, aux_lem_10182])

theorem aux_eq_lem_12375 (S : aux_sym_348 2 K F D) {t : F} (ht : t ≠ 0) : aux_sym_6360 (max 1 (S.aux_sym_6643 t)) = max 0 (aux_sym_6360 (S.aux_sym_6643 t)) := by
  have aux_sym_5630 : S.aux_sym_6643 t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  rcases le_total (S.aux_sym_6643 t) 1 with h | h
  · rw [max_eq_left h, aux_sym_1385, max_eq_left (aux_sym_7012 aux_sym_5630 h)]
  · have := aux_sym_3252.aux_le_lem_1915 one_ne_zero aux_sym_5630 h
    rw [aux_sym_1385] at this
    rw [max_eq_right h, max_eq_right this]

theorem aux_eq_zero_lem_797 (S : aux_sym_348 2 K F D) (t : F) : aux_sym_9748 (max 1 (S.aux_sym_6643 t)) = 0 := by
  rcases le_total (S.aux_sym_6643 t) 1 with h | h
  · rw [max_eq_left h, aux_lem_10182]
  · rw [max_eq_right h, S.aux_sym_4058]

theorem aux_le_lem_5382 (S : aux_sym_348 2 K F D) {g t : F} (k : ℕ) (hg : g ≠ 0) (ht : t ≠ 0) (h : aux_decl_26 S g t k ≤ 0) :
    S.aux_sym_6643 g ≤ max 1 (S.aux_sym_6643 t) ^ k := by
  have aux_sym_10007 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have aux_sym_10920 : max 1 (S.aux_sym_6643 t) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  unfold aux_decl_26 at h
  have l : aux_sym_6360 (S.aux_sym_6643 g) ≤ aux_sym_6360 (max 1 (S.aux_sym_6643 t) ^ k) := by rw [aux_lem_27474 aux_sym_10920, aux_eq_lem_12375 S ht]; linarith
  refine (aux_sym_2097 aux_sym_10007 (pow_ne_zero _ aux_sym_10920)).2 ?_
  rcases l.lt_or_eq with l | l
  · exact Or.inl l
  · exact Or.inr ⟨l, by rw [aux_eq_lem_11043 aux_sym_10920, aux_eq_zero_lem_797, mul_zero, S.aux_sym_4058]⟩

section lt_of_complex_norm_lem_5
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {aux_sym_10853 : (F → F) → Set F}
variable {a : Fin 4 → F} {la : K}

theorem mem_of_subalgebra_lem_19 {R : Subalgebra K F} {x : F} (hx : x ∈ R) (c : K) : x / ι c ∈ R := by
  rw [div_eq_mul_inv, ← map_inv₀]; exact R.mul_mem hx (R.algebraMap_mem _)

theorem lt_of_complex_norm_lem_5 (C : Complex 2 K F D base aux_sym_10853) (core : Core C) (hN : ∀ x, norm_aux K (C.S x).aux_sym_6643)
    (hs : AuxStruct10 D a la) (h2 : ‖(2 : K)‖ = 1 / 2) {μ : ℝ} (hμ : aux_sym_326 (1 / 4) ≤ μ) {κ π : K}
    (hκ : ‖2 * κ‖ * μ ^ 2 < ‖π‖) (hπ : π ≠ 0) {aux_sym_3129 aux_sym_2778 : F} (hy0 : aux_sym_3129 ∈ AuxNs1678 K (a 1) 3)
    (hy1 : aux_sym_2778 ∈ AuxNs1678 K (a 1) 3) (h1 : (1 : F) ∈ base) (hab : ∀ i, a i ∈ base)
    (hpb : ∀ i j, aux_sym_9366 D a la i j ∈ base) (hyb : aux_sym_3129 ∈ base ∧ aux_sym_2778 ∈ base)
    (hT : ∀ δ, a 1 ∈ aux_sym_10853 δ ∧ (a 1)⁻¹ ∈ aux_sym_10853 δ ∧ ι (8 * κ / π) ∈ aux_sym_10853 δ ∧ (∀ i, a i ∈ aux_sym_10853 δ) ∧
      (∀ i j, aux_sym_9366 D a la i j ∈ aux_sym_10853 δ) ∧ (ι κ * AuxNs2214.aux_sym_3 D δ a 3 / ι la - aux_sym_3129) / ι π ∈ aux_sym_10853 δ ∧
      (-(ι κ * AuxNs2214.aux_sym_3 D δ a 1) / (a 1 * ι la) - aux_sym_2778) / ι π ∈ aux_sym_10853 δ) :
    ∃ θ < 0, aux_sym_3252.AuxStruct302 C (fun δ => (ι κ * AuxNs2214.aux_sym_3 D δ a 3 / ι la - aux_sym_3129) / ι π) (a 1) 3 θ ∧
      aux_sym_3252.AuxStruct302 C (fun δ => (-(ι κ * AuxNs2214.aux_sym_3 D δ a 1) / (a 1 * ι la) - aux_sym_2778) / ι π) (a 1) 3 θ := by
  have n := hs.aux_sym_3958.ne
  have aux_sym_9449 := n 1
  have hla : ι la ≠ 0 := (map_ne_zero _).2 hs.ne
  have hpi : ι π ≠ 0 := (map_ne_zero _).2 hπ
  have hD : D (a 1) ≠ 0 := fun h => hs.aux_sym_3958.aux_sym_8187 1 3 (by decide) (by
    rw [aux_sym_68, hs.one, h, Derivation.map_one_eq_zero]; ring)
  have aux_sym_10261 : ∀ z i, (C.S z).aux_sym_6643 (a i) ≤ max 1 ((C.S z).aux_sym_6643 (a 1)) := fun z i => by
    have := aux_sym_7991 C core hN 1 (n i) hD h1 ⟨hab i, hab 1⟩
      (fun δ => ⟨(hT δ).2.2.2.1 i, (hT δ).1, (hT δ).2.1⟩) (aux_sym_4305 hs i)
      (fun x hx => aux_sym_7012 ((Valuation.ne_zero_iff _).2 (n i)) (aux_le_lem_3573 (C.S x) hx hs i)) z
    simpa using aux_le_lem_5382 (C.S z) 1 (n i) aux_sym_9449 this
  have bp : ∀ z i j, (C.S z).aux_sym_6643 (aux_sym_9366 D a la i j) ≤ max 1 ((C.S z).aux_sym_6643 (a 1)) ^ 2 := fun z i j => by
    by_cases hij : i = j
    · subst hij
      rw [show aux_sym_9366 D a la i i = 0 by simp [aux_sym_9366, aux_sym_68]]; rw [Valuation.map_zero]; exact zero_le'
    have p0 : aux_sym_9366 D a la i j ≠ 0 := div_ne_zero (hs.aux_sym_3958.aux_sym_8187 j i (Ne.symm hij)) hla
    have := aux_sym_7991 C core hN 2 p0 hD h1 ⟨hpb i j, hab 1⟩
      (fun δ => ⟨(hT δ).2.2.2.2.1 i j, (hT δ).1, (hT δ).2.1⟩) (aux_sym_3426 hs i j)
      (fun x hx => aux_sym_7012 ((Valuation.ne_zero_iff _).2 p0) (by
        have := (hs.le i j).2 _ hx 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this)) z
    exact aux_le_lem_5382 (C.S z) 2 p0 aux_sym_9449 this
  have h_step_1581 : ∀ u : Valuation F Γ, aux_sym_9762 K u → u (ι κ) ≤ 1 := fun u hu => by
    have := AuxNs1678.c (K := K) (t := a 1) κ u hu; rwa [pow_zero] at this
  have h_step_27378 : ∀ δ, (fun δ => (ι κ * AuxNs2214.aux_sym_3 D δ a 3 / ι la - aux_sym_3129) / ι π) δ ∈ aux_sym_10853 δ ∧ a 1 ∈ aux_sym_10853 δ ∧
      (a 1)⁻¹ ∈ aux_sym_10853 δ := fun δ => ⟨(hT δ).2.2.2.2.2.1, (hT δ).1, (hT δ).2.1⟩
  have h_step_13148 : ∀ δ, (fun δ => (-(ι κ * AuxNs2214.aux_sym_3 D δ a 1) / (a 1 * ι la) - aux_sym_2778) / ι π) δ ∈ aux_sym_10853 δ ∧ a 1 ∈ aux_sym_10853 δ ∧
      (a 1)⁻¹ ∈ aux_sym_10853 δ := fun δ => ⟨(hT δ).2.2.2.2.2.2, (hT δ).1, (hT δ).2.1⟩
  have h_step_28956 : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) →
      (fun δ => (ι κ * AuxNs2214.aux_sym_3 D δ a 3 / ι la - aux_sym_3129) / ι π) δ ∈ R := fun R hR δ h_step_15305 => by
    have hm := aux_mem_lem_550 R δ h_step_15305 (fun i => hR _ (hab i)) 3
    exact mem_of_subalgebra_lem_19 (R.sub_mem (mem_of_subalgebra_lem_19 (R.mul_mem (R.algebraMap_mem κ) hm.1) la) (hR _ hyb.1).1) π
  have h_step_19120 : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) →
      (fun δ => (-(ι κ * AuxNs2214.aux_sym_3 D δ a 1) / (a 1 * ι la) - aux_sym_2778) / ι π) δ ∈ R := fun R hR δ h_step_15305 => by
    have hm := aux_mem_lem_550 R δ h_step_15305 (fun i => hR _ (hab i)) 1
    show (-(ι κ * AuxNs2214.aux_sym_3 D δ a 1) / (a 1 * ι la) - aux_sym_2778) / ι π ∈ R
    rw [show -(ι κ * AuxNs2214.aux_sym_3 D δ a 1) / (a 1 * ι la) = -(ι κ * AuxNs2214.aux_sym_3 D δ a 1) * (a 1)⁻¹ / ι la by ring]
    exact mem_of_subalgebra_lem_19 (R.sub_mem (mem_of_subalgebra_lem_19 (R.mul_mem (R.neg_mem (R.mul_mem (R.algebraMap_mem κ) hm.1))
      (hR _ (hab 1)).2) la) (hR _ hyb.2).1) π
  have h_step_25338 : ∀ (δ : F → F) (u : Valuation F Γ), aux_sym_9762 K u → (∀ x, u (δ x) ≤ u x) →
      u ((fun δ => (ι κ * AuxNs2214.aux_sym_3 D δ a 3 / ι la - aux_sym_3129) / ι π) δ) ≤ max 1 (u (a 1)) ^ 3 := fun δ u hu hδ => by
    obtain ⟨aux_sym_838, -⟩ := le_of_valuation_lem_351 hs δ u hu hδ
    show u ((ι κ * AuxNs2214.aux_sym_3 D δ a 3 / ι la - aux_sym_3129) / ι π) ≤ _
    rw [map_div₀, aux_lem_24280 hu hπ, div_one]
    refine (u.map_sub _ _).trans (max_le ?_ (hy0 u hu))
    rw [map_div₀, aux_lem_24280 hu hs.ne, div_one, u.map_mul]
    calc u (ι κ) * u (AuxNs2214.aux_sym_3 D δ a 3) ≤ 1 * (u (ι la) * max 1 (u (a 1)) ^ 3) := mul_le_mul' (h_step_1581 u hu) aux_sym_838
      _ = max 1 (u (a 1)) ^ 3 := by rw [aux_lem_24280 hu hs.ne, one_mul, one_mul]
  have h_step_2284 : ∀ (δ : F → F) (u : Valuation F Γ), aux_sym_9762 K u → (∀ x, u (δ x) ≤ u x) →
      u ((fun δ => (-(ι κ * AuxNs2214.aux_sym_3 D δ a 1) / (a 1 * ι la) - aux_sym_2778) / ι π) δ) ≤ max 1 (u (a 1)) ^ 3 := fun δ u hu hδ => by
    obtain ⟨-, p1⟩ := le_of_valuation_lem_351 hs δ u hu hδ
    show u ((-(ι κ * AuxNs2214.aux_sym_3 D δ a 1) / (a 1 * ι la) - aux_sym_2778) / ι π) ≤ _
    rw [show -(ι κ * AuxNs2214.aux_sym_3 D δ a 1) / (a 1 * ι la) = -(ι κ * (AuxNs2214.aux_sym_3 D δ a 1 / a 1)) / ι la by ring]
    rw [map_div₀, aux_lem_24280 hu hπ, div_one]
    refine (u.map_sub _ _).trans (max_le ?_ (hy1 u hu))
    rw [map_div₀, aux_lem_24280 hu hs.ne, div_one, Valuation.map_neg, u.map_mul]
    calc u (ι κ) * u (AuxNs2214.aux_sym_3 D δ a 1 / a 1) ≤ 1 * (u (ι la) * max 1 (u (a 1)) ^ 3) := mul_le_mul' (h_step_1581 u hu) p1
      _ = max 1 (u (a 1)) ^ 3 := by rw [aux_lem_24280 hu hs.ne, one_mul, one_mul]
  by_cases h_step_18868 : κ = 0
  · subst h_step_18868
    refine ⟨-1, by norm_num, ⟨h_step_27378, h_step_28956, h_step_25338, fun z d => Or.inl ?_⟩, ⟨h_step_13148, h_step_19120, h_step_2284, fun z d => Or.inl ?_⟩⟩
    · simp
    · simp
  have h_step_21241 : (8 : K) ≠ 0 := by
    intro h; have := congrArg norm h
    rw [show (8 : K) = 2 * 2 * 2 by norm_num, norm_mul, norm_mul, h2, norm_zero] at this; norm_num at this
  have h_step_18009 : (8 * κ / π : K) ≠ 0 := div_ne_zero (mul_ne_zero h_step_21241 h_step_18868) hπ
  have hcc : ∀ z, aux_sym_6360 ((C.S z).aux_sym_6643 (ι (8 * κ / π))) = aux_sym_6360 ((C.S C.root).aux_sym_6643 (ι (8 * κ / π))) := by
    intro z
    have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) C.root y →
        aux_sym_6360 ((C.S y).aux_sym_6643 (ι (8 * κ / π))) = aux_sym_6360 ((C.S C.root).aux_sym_6643 (ι (8 * κ / π))) := by
      intro y hy
      induction hy with
      | refl => rfl
      | @tail y z _ hyz ih =>
        obtain ⟨d, d', he⟩ := hyz
        obtain ⟨-, len, -, hl⟩ := C.edge _ _ he
        have e := (hl _ ((hT _).2.2.1)).2.1
        simp only [] at e
        rw [(C.S y).const, Int.cast_zero, mul_zero, sub_zero, (C.S z).size, (C.S y).size] at e
        rw [e, ih]
    exact key z (C.conn z)
  set θ := aux_sym_6360 ((C.S C.root).aux_sym_6643 (ι (8 * κ / π))) with hθ
  have h_step_19383 : ∀ z, (C.S z).aux_sym_6643 (ι (8 * κ / π)) ≠ 0 := fun z => (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 h_step_18009)
  have aux_sym_517 : θ < 0 := by
    have aux_sym_3490 : (1 / 2 : ℝ) ≤ μ ^ 4 := by
      have := pow_le_pow_left₀ (aux_lt_lem_1028 _).le hμ 4
      rwa [aux_sym_2163 _ 4 1 (by norm_num), pow_one] at this
    have h_step_30105 : ‖(8 : K) * κ‖ = ‖2 * κ‖ / 4 := by
      rw [show (8 : K) * κ = 2 * 2 * (2 * κ) by ring, norm_mul, norm_mul, h2]; ring
    have lt : ‖(8 * κ / π : K)‖ < ‖(1 : K)‖ := by
      rw [norm_div, norm_one, div_lt_one (norm_pos_iff.2 hπ), h_step_30105]
      have : (1 / 4 : ℝ) ≤ μ ^ 2 := by nlinarith [sq_nonneg μ]
      nlinarith [norm_nonneg (2 * κ)]
    have aux_sym_3055 := lt_of_valuation_norm_lem (hN C.root) lt
    rw [map_one, Valuation.map_one] at aux_sym_3055
    rcases (aux_sym_7012 (h_step_19383 _) aux_sym_3055.le).lt_or_eq with h | h
    · exact h
    · exact absurd (aux_eq_lem_12113 (h_step_19383 _) one_ne_zero (by rw [h, aux_sym_1385]) (by rw [(C.S C.root).aux_sym_4058, aux_lem_10182])) aux_sym_3055.ne
  have h_step_44585 : (8 : F) ≠ 0 := by rw [← map_ofNat ι 8]; exact (map_ne_zero _).2 h_step_21241
  have h_step_3770 : ∀ (z : C.V) (x m : F), x = ι (8 * κ / π) * (m / ι (8 * la)) →
      (C.S z).aux_sym_6643 m ≤ (C.S z).aux_sym_6643 (ι (8 * la)) * max 1 ((C.S z).aux_sym_6643 (a 1)) ^ 3 →
      (C.S z).aux_sym_6643 x = 0 ∨ aux_sym_6360 ((C.S z).aux_sym_6643 x) ≤ θ + (3 : ℕ) * max 0 (aux_sym_6360 ((C.S z).aux_sym_6643 (a 1))) := by
    intro z x m hx hm
    by_cases x0 : x = 0
    · left; rw [x0, Valuation.map_zero]
    right
    have aux_sym_5737 : max 1 ((C.S z).aux_sym_6643 (a 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    have aux_sym_8364 : (C.S z).aux_sym_6643 (ι (8 * la)) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 (mul_ne_zero h_step_21241 hs.ne))
    have b : (C.S z).aux_sym_6643 x ≤ (C.S z).aux_sym_6643 (ι (8 * κ / π)) * max 1 ((C.S z).aux_sym_6643 (a 1)) ^ 3 := by
      rw [hx, (C.S z).aux_sym_6643.map_mul, map_div₀ (C.S z).aux_sym_6643]
      refine mul_le_mul_right ?_ _
      rw [div_le_iff₀ (zero_lt_iff.2 aux_sym_8364), mul_comm]; exact hm
    have := aux_sym_3252.aux_le_lem_1915 ((Valuation.ne_zero_iff _).2 x0) (mul_ne_zero (h_step_19383 z) (pow_ne_zero _ aux_sym_5737)) b
    rw [aux_lem_10854 (h_step_19383 z) (pow_ne_zero _ aux_sym_5737), aux_lem_27474 aux_sym_5737, aux_eq_lem_12375 (C.S z) aux_sym_9449, hcc z] at this
    exact this
  refine ⟨θ, aux_sym_517, ⟨h_step_27378, h_step_28956, h_step_25338, fun z d => ?_⟩, ⟨h_step_13148, h_step_19120, h_step_2284, fun z d => ?_⟩⟩
  · have aux_sym_7690 := (aux_le_lem_9583 (C.S z) hs _ (le_max_left _ _) (aux_sym_10261 z) (bp z) d).1
    refine h_step_3770 z _ _ ?_ aux_sym_7690
    simp only [map_div₀, map_mul, map_ofNat]
    field_simp
    ring
  · have aux_sym_7690 := (aux_le_lem_9583 (C.S z) hs _ (le_max_left _ _) (aux_sym_10261 z) (bp z) d).2
    have e := h_step_3770 z (-((fun δ => (-(ι κ * AuxNs2214.aux_sym_3 D δ a 1) / (a 1 * ι la) - aux_sym_2778) / ι π) ((C.S z).δ d) -
      (fun δ => (-(ι κ * AuxNs2214.aux_sym_3 D δ a 1) / (a 1 * ι la) - aux_sym_2778) / ι π) (C.S z).δ0)) _ ?_ aux_sym_7690
    · rw [Valuation.map_neg] at e; exact e
    · simp only [map_div₀, map_mul, map_ofNat]
      field_simp
      ring
end lt_of_complex_norm_lem_5

end aux_sym_5167.AuxNs1900.ValuationDerivationNs18
