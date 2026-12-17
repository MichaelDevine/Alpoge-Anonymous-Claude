import Proofs.NumberField.NumberFieldMvpolyPoly4
import Proofs.MvPolynomial.MvpolyMatrixDetEq33
import Proofs.NumberField.NumberFieldMvpolyPolyLe7

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.V.AuxNs391.AuxNs4013
open aux_sym_5167.V.AuxNs391.NumberFieldDerivationNs2 aux_sym_5167.V.AuxNs391.NumberFieldMvpolyNs15
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_5167.AuxNs108 (aux_sym_6738 aux_decl_136)
open Fintype (card)

namespace AuxNs5739

theorem eq_of_mvpoly_lem_295 {γ δ ι S : Type} [CommRing S] (c : γ ⊕ δ → S) (t : ι → S)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_636 c t (rename (Sum.map Sum.inl id) q) = aux_sym_636 (c ∘ Sum.inl) t q := by
  simp only [aux_sym_636, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext l
  rcases l with k | k <;> rfl

theorem eq_of_mvpoly_poly_lem_64 {γ δ ι S : Type} [CommRing S] (c : γ ⊕ δ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyEvalDef_14 c t θ (P.map (rename (Sum.map Sum.inl id)).toRingHom) = mvpolyPolyEvalDef_14 (c ∘ Sum.inl) t θ P := by
  have h : (aux_sym_636 c t).comp (rename (Sum.map Sum.inl id) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] _).toRingHom =
      aux_sym_636 (c ∘ Sum.inl) t :=
    RingHom.ext fun q => eq_of_mvpoly_lem_295 c t q
  simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_map, h]

theorem of_mvpoly_poly_lem_100 {σ τ : Type} {n : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (f : σ → τ)
    (h : AuxNs4315 n P) : AuxNs4315 n (P.map (rename f).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans h.1, fun k => by
    rw [Polynomial.coeff_map]; exact AuxNs3435.aux_sym_10023 (h.2 k) f⟩

theorem aux_lem_22205 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (h : mvpolyDef_257 e r t) (he : e ≤ e') (hr : r ≤ r') : mvpolyDef_257 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

theorem aux_sym_7553 {γ σ : Type} [Fintype γ] {s r n n' : ℕ} {𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (h : 𝒮.AuxNs32 ρ n) (hn : n ≤ n') : 𝒮.AuxNs32 ρ n' :=
  ⟨h.1.trans hn, of_mvpoly_poly_lem_7 h.2.1 hn, of_mvpoly_poly_lem_7 h.2.2.1 hn, fun l => of_mvpoly_poly_lem_7 (h.2.2.2.1 l) hn,
    fun i => AuxNs3435.aux_sym_6714 hn (h.2.2.2.2 i)⟩

theorem aux_le_lem_8140 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (g i : ℕ) : (G^[i] g + 2) ^ 2 ≤ G^[i + 1] g := by
  rw [Function.iterate_succ_apply']
  exact aux_le_lem_4667 hG _

theorem aux_lem_192 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] g ≤ G^[j] g :=
  (monotone_nat_of_le_succ (f := fun i => G^[i] g) fun n => by nlinarith [aux_le_lem_8140 hG g n]) h

theorem aux_le_lem_5201 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (g : ℕ) {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    G^[i] g * G^[j] g ≤ G^[k + 1] g := by
  have h1 := aux_lem_192 hG g hi
  have h2 := aux_lem_192 hG g hj
  have h3 := aux_le_lem_8140 hG g k
  nlinarith [Nat.mul_le_mul h1 h2]

theorem aux_le_lem_5481 {p q U h k : ℝ} (hp : 0 ≤ p) (hq : 1 ≤ q) (hpq : p * q ≤ U) (hh : 1 ≤ h) (hk : 0 ≤ k) :
    p * (q * h + k) ≤ U * (h + k) := by
  have e1 : p * k ≤ p * q * k := by nlinarith [mul_le_mul_of_nonneg_left hq hp]
  have e2 : p * q * (h + k) ≤ U * (h + k) := mul_le_mul_of_nonneg_right hpq (by linarith)
  nlinarith

end AuxNs5739

open AuxNs5739

theorem aux_lem_11663 : auxDef_4731 := by
  intro h_step_8321 h_step_39188 h_step_14946 hV aux_sym_5952 hS h_step_47134 h_step_11688 h_step_40680 h_step_18731 a G G' aux_sym_5024 h_step_26224 _ h_step_17875 hInv hFH F _ _ σ _ _ r 𝓛 c₀ g x V A ρ ha
    hρ hsize h_step_31185 t
  have hG := aux_sym_5024.1
  let z₀ : aux_sym_5167.V.AuxStruct13 F F := ⟨⊤, (⊤ : Subring F).subtype⟩
  have aux_sym_1515 : z₀.val ∘ c₀ = c₀ := funext fun k => by simp [aux_sym_5167.V.AuxStruct13.val, z₀]
  have het := aux_sym_5952 F σ r 𝓛 c₀ x V A h_step_31185
  obtain ⟨K', _, _, x', z', -, hF, hx', aux_sym_6647, hind, -⟩ := h_step_18731 F F 𝓛.γ (σ ⊕ Fin r) z₀ c₀
    (Finset.univ.map (aux_decl_202 𝓛)) (aux_sym_2690 𝓛) x (fun k => trivial) (by simp [z₀]) (by rw [aux_sym_1515]; exact het)
  set T := Finset.univ.map (aux_decl_202 𝓛) with hT
  have hφ : ∀ {y : K'} (h : y ∈ z'.A), z'.φ ⟨y, h⟩ = z'.val y := fun h => by
    simp [aux_sym_5167.V.AuxStruct13.val, h]
  let xA : σ ⊕ Fin r → z'.A := fun l => ⟨x' l, (hx' l).1⟩
  have hxA : ∀ l, z'.φ (xA l) = x l := fun l => by rw [hφ]; exact (hx' l).2
  have hq : ∀ q : F, algebraMap F K' q ∈ z'.A ∧ z'.val (algebraMap F K' q) = q := fun q => by
    have := hF q trivial; simpa [aux_sym_5167.V.AuxStruct13.val, z₀] using this
  let aux_sym_3147 : F → z'.A := fun q => ⟨algebraMap F K' q, (hq q).1⟩
  have h_step_290 : ∀ q, z'.φ (aux_sym_3147 q) = q := fun q => by rw [hφ]; exact (hq q).2
  have h_step_7963 : mvpolyFinsetAevalDef_14 T (fun i => subst c₀ (aux_sym_2690 𝓛 i)) x' := by
    refine h_step_39188 F 𝓛.γ (σ ⊕ Fin r) K' z'.A z'.φ c₀ (aux_sym_3147 ∘ c₀) (fun k => rfl) (fun k => h_step_290 _) T (aux_sym_2690 𝓛) xA x hxA
      (fun i hi => ?_) het
    rw [← AuxNs4848.aux_sym_9795]
    exact aux_sym_6647 i hi
  have h_step_33993 : AlgebraicIndependent F (x' ∘ aux_decl_202 𝓛) :=
    hind.comp (fun j => ⟨aux_decl_202 𝓛 j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩)
      (fun i j h => (aux_decl_202 𝓛).injective (congrArg Subtype.val h))
  have h_step_17762 : ∀ i, aux_sym_388 g (aux_sym_2690 𝓛 i) := by
    rintro (i | i)
    · exact AuxNs3435.aux_sym_10023 (hsize.2.1 i) _
    · exact hsize.2.2 i
  have hsa : 𝓛.s ≤ a := by
    have := Fintype.card_le_of_embedding 𝓛.e
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨γ', _, c', j, θ, W, B, A', h_step_51578, hθ, h_step_39649, h_step_16121, h_step_51502, h_step_16576, hgen⟩ := h_step_17875 g 𝓛.s F K' 𝓛.γ (σ ⊕ Fin r) c₀
    (aux_decl_202 𝓛) (aux_sym_2690 𝓛) x' (by simpa [Fintype.card_sum] using ha) hsize.1 h_step_17762 h_step_7963 h_step_33993
  obtain ⟨h_step_30850, aux_sym_2099, hB0, hAx⟩ := hgen
  set h_step_43419 := aux_sym_636 (algebraMap F K' ∘ c') x' θ with h_step_11649
  have h_step_13691 : 1 ≤ aux_decl_136 c₀ := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => AuxNs1934.AuxNs47.AuxNs1589.aux_sym_6339 (c₀ k)
    simp only [aux_decl_136]
    linarith
  have hc' : ∀ k, ht (c' k) ≤ G g * aux_decl_136 c₀ := h_step_51578.2.2
  have h_step_47354 : g ≤ G g := by nlinarith [aux_le_lem_4667 hG g]
  have h_step_33630 : 1 ≤ G g := by nlinarith [aux_le_lem_4667 hG g]
  have hH : 1 ≤ (G g : ℝ) * aux_decl_136 c₀ := by
    have : (1 : ℝ) ≤ G g := by exact_mod_cast h_step_33630
    nlinarith
  obtain ⟨δ, _, d, W₁, h_step_13218, hδ, h_step_14102, hd, h_step_55805, h_step_39457, aux_sym_3171⟩ := h_step_47134 a G hG h_step_26224 hFH F K' γ' 𝓛.s (G g) c'
    (x' ∘ aux_decl_202 𝓛) h_step_43419 W (G g * aux_decl_136 c₀) hsa h_step_51578.2.1 h_step_16576 h_step_39649 hH hc' h_step_33993 h_step_30850 aux_sym_2099
  set c'' : γ' ⊕ δ → F := Sum.elim c' d with aux_sym_1661
  set B₁ := B.map (rename (Sum.map Sum.inl id) : MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ →ₐ[ℤ] _).toRingHom with hB₁
  set A₁ := fun l => (A' l).map (rename (Sum.map Sum.inl id) :
    MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ →ₐ[ℤ] MvPolynomial ((γ' ⊕ δ) ⊕ Fin 𝓛.s) ℤ).toRingHom with hA₁
  set θ₁ : MvPolynomial ((γ' ⊕ δ) ⊕ (σ ⊕ Fin r)) ℤ := rename (Sum.map Sum.inl id) θ with hθ₁
  have h_step_36917 : aux_sym_636 (algebraMap F K' ∘ c'') x' θ₁ = h_step_43419 := by
    rw [hθ₁, eq_of_mvpoly_lem_295]; rfl
  have h_step_20115 : mvpolyPolyEvalDef_14 (algebraMap F K' ∘ c'') (x' ∘ aux_decl_202 𝓛) h_step_43419 B₁ ≠ 0 := by
    rw [hB₁, eq_of_mvpoly_poly_lem_64]; exact hB0
  have h_step_8233 : ∀ l, mvpolyPolyEvalDef_14 (algebraMap F K' ∘ c'') (x' ∘ aux_decl_202 𝓛) h_step_43419 B₁ * x' l =
      mvpolyPolyEvalDef_14 (algebraMap F K' ∘ c'') (x' ∘ aux_decl_202 𝓛) h_step_43419 (A₁ l) := fun l => by
    rw [hB₁, hA₁, eq_of_mvpoly_poly_lem_64, eq_of_mvpoly_poly_lem_64]; exact hAx l
  set ϑ : F := aux_sym_636 c'' x θ₁ with aux_sym_4395
  let aux_sym_10311 : γ' ⊕ δ → z'.A := fun k => aux_sym_3147 (c'' k)
  let h_step_43996 : z'.A := aux_sym_636 aux_sym_10311 xA θ₁
  have hsub : ∀ P, ((mvpolyPolyEvalDef_14 aux_sym_10311 (xA ∘ aux_decl_202 𝓛) h_step_43996 P : z'.A) : K') =
      mvpolyPolyEvalDef_14 (algebraMap F K' ∘ c'') (x' ∘ aux_decl_202 𝓛) h_step_43419 P := fun P => by
    have h1 := eq_of_mvpoly_poly_lem_26 z'.A.subtype aux_sym_10311 (xA ∘ aux_decl_202 𝓛) h_step_43996 P
    have h2 := of_mvpoly_lem_168 z'.A.subtype aux_sym_10311 xA θ₁
    simp only [Subring.coe_subtype] at h1 h2
    rw [h1, h2, ← h_step_36917]; rfl
  have h_step_54585 : z'.φ ∘ aux_sym_10311 = c'' := funext fun k => h_step_290 _
  have hxφ : z'.φ ∘ xA = x := funext hxA
  have hspec : ∀ P, z'.φ (mvpolyPolyEvalDef_14 aux_sym_10311 (xA ∘ aux_decl_202 𝓛) h_step_43996 P) = mvpolyPolyEvalDef_14 c'' t ϑ P := fun P => by
    rw [eq_of_mvpoly_poly_lem_26, of_mvpoly_lem_168, h_step_54585, ← Function.comp_assoc, hxφ]; rfl
  have h_step_4023 : ∀ P, mvpolyPolyEvalDef_14 (algebraMap F K' ∘ c'') (x' ∘ aux_decl_202 𝓛) h_step_43419 P = 0 → mvpolyPolyEvalDef_14 c'' t ϑ P = 0 := by
    intro P h
    have : mvpolyPolyEvalDef_14 aux_sym_10311 (xA ∘ aux_decl_202 𝓛) h_step_43996 P = 0 := Subtype.ext (by rw [hsub]; exact h)
    rw [← hspec, this, map_zero]
  have h_step_24503 : ∀ l, mvpolyPolyEvalDef_14 c'' t ϑ B₁ * x l = mvpolyPolyEvalDef_14 c'' t ϑ (A₁ l) := fun l => by
    have : mvpolyPolyEvalDef_14 aux_sym_10311 (xA ∘ aux_decl_202 𝓛) h_step_43996 B₁ * xA l = mvpolyPolyEvalDef_14 aux_sym_10311 (xA ∘ aux_decl_202 𝓛) h_step_43996 (A₁ l) :=
      Subtype.ext (by push_cast; rw [hsub, hsub]; exact h_step_8233 l)
    have := congrArg z'.φ this
    rwa [map_mul, hspec, hspec, hxA] at this
  have h_step_168 : mvpolyPolyEvalDef_14 c'' t ϑ W₁ = 0 := h_step_4023 W₁ h_step_55805
  have h_step_17400 : ∀ q, ((aux_sym_636 aux_sym_10311 (xA ∘ aux_decl_202 𝓛) q : z'.A) : K') = aux_sym_636 (algebraMap F K' ∘ c'') (x' ∘ aux_decl_202 𝓛) q :=
    fun q => by rw [← Subring.coe_subtype, of_mvpoly_lem_168]; rfl
  have h_step_19035 : ∀ q, z'.φ (aux_sym_636 aux_sym_10311 (xA ∘ aux_decl_202 𝓛) q) = aux_sym_636 c'' t q := fun q => by
    rw [of_mvpoly_lem_168, h_step_54585, ← Function.comp_assoc, hxφ]; rfl
  have h12 : G g ≤ G (G g) := aux_lem_192 hG g (i := 1) (j := 2) (by norm_num)
  have h23 : (G (G g) + 2) ^ 2 ≤ G^[3] g := aux_le_lem_8140 hG g 2
  have h2n : 2 * G (G g) ≤ G^[3] g := by nlinarith
  have h_step_92 : card (γ' ⊕ δ) ≤ G^[3] g := by
    rw [Fintype.card_sum]
    have : card γ' ≤ G g := h_step_51578.2.1
    nlinarith
  have h_step_39626 : ∀ k, ht (c'' k) ≤ G^[5] g * aux_decl_136 c₀ := by
    have h_step_8262 : G g ≤ G^[5] g := aux_lem_192 hG g (i := 1) (j := 5) (by norm_num)
    have h_step_13364 : G^[3] (G g) * G g ≤ G^[5] g := aux_le_lem_5201 hG g (i := 4) (j := 1) (k := 4) (by norm_num)
      (by norm_num)
    rintro (k | k)
    · calc ht (c'' (.inl k)) = ht (c' k) := rfl
        _ ≤ G g * aux_decl_136 c₀ := hc' k
        _ ≤ G^[5] g * aux_decl_136 c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_8262) (by linarith)
    · calc ht (c'' (.inr k)) = ht (d k) := rfl
        _ ≤ G^[3] (G g) * (G g * aux_decl_136 c₀) := hd k
        _ = ((G^[3] (G g) * G g : ℕ) : ℝ) * aux_decl_136 c₀ := by push_cast; ring
        _ ≤ G^[5] g * aux_decl_136 c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_13364) (by linarith)
  have hsum : 1 + ∑ k, ht (c'' k) ≤ ((1 + G^[3] g * G^[5] g : ℕ) : ℝ) * aux_decl_136 c₀ := by
    have h1 : ∑ k, ht (c'' k) ≤ card (γ' ⊕ δ) * (G^[5] g * aux_decl_136 c₀) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => h_step_39626 k
    have hcard : (card (γ' ⊕ δ) : ℝ) ≤ G^[3] g := by exact_mod_cast h_step_92
    have h0 : (0 : ℝ) ≤ G^[5] g * aux_decl_136 c₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hcard h0]
  have h_step_256 : G^[9] g ≤ G' g := aux_sym_5024.2 g
  have h_step_41840 : G^[7] g ≤ G^[9] g := aux_lem_192 hG g (by norm_num)
  have hrel : ∀ b, AuxNs4315 (2 * G (G g)) b → mvpolyPolyEvalDef_14 (algebraMap F K' ∘ c'') (x' ∘ aux_decl_202 𝓛) h_step_43419 b ≠ 0 →
      mvpolyPolyEvalDef_14 c'' t ϑ b = 0 → mvpolyDef_257 (G' g) (G' g * aux_decl_136 c₀) t := by
    intro b hb' aux_sym_8036 hz
    obtain ⟨q, b'', hqb, -, aux_sym_2439, h_step_12378⟩ := hInv (2 * G (G g)) K' (γ' ⊕ δ) (Fin 𝓛.s) _ _ h_step_43419 W₁ b h_step_13218
      (of_mvpoly_poly_lem_7 h_step_14102 (by omega)) hb' h_step_55805 h_step_39457 aux_sym_8036
    have hqt : aux_sym_636 c'' t q = 0 := by
      have e1 : aux_sym_636 aux_sym_10311 (xA ∘ aux_decl_202 𝓛) q = mvpolyPolyEvalDef_14 aux_sym_10311 (xA ∘ aux_decl_202 𝓛) h_step_43996 b'' * mvpolyPolyEvalDef_14 aux_sym_10311 (xA ∘ aux_decl_202 𝓛) h_step_43996 b :=
        Subtype.ext (by push_cast; rw [h_step_17400, hsub, hsub]; exact h_step_12378)
      have e2 := congrArg z'.φ e1
      rwa [map_mul, hspec, hspec, hz, mul_zero, h_step_19035] at e2
    have hR := h_step_14946 G h_step_26224 F (γ' ⊕ δ) K' 𝓛.s _ c'' (x' ∘ aux_decl_202 𝓛) q t hqb aux_sym_2439 hqt
    have h_step_29335 : G (2 * G (G g)) ≤ G^[4] g := hG.1 h2n
    have h_step_42187 : G (G (2 * G (G g))) ≤ G^[5] g := hG.1 h_step_29335
    have h_step_18467 : G^[3] g * G^[5] g ≤ G^[6] g := aux_le_lem_5201 hG g (by norm_num) (by norm_num)
    have h_step_1224 : G^[5] g ≤ G^[6] g := aux_lem_192 hG g (by norm_num)
    have h_step_40069 : (G^[6] g + 2) ^ 2 ≤ G^[7] g := aux_le_lem_8140 hG g 6
    have hN : G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) ≤ G' g := by
      calc G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) ≤ (G^[6] g + 2) * (G^[6] g + 2) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ ≤ G' g := by nlinarith
    refine aux_lem_22205 hR ?_ ?_
    · have : G^[4] g ≤ G^[9] g := aux_lem_192 hG g (by norm_num)
      omega
    · calc (G (G (2 * G (G g))) : ℝ) * (1 + ∑ k, ht (c'' k))
          ≤ G (G (2 * G (G g))) * (((1 + G^[3] g * G^[5] g : ℕ) : ℝ) * aux_decl_136 c₀) :=
            mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
        _ = ((G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) : ℕ) : ℝ) * aux_decl_136 c₀ := by push_cast; ring
        _ ≤ G' g * aux_decl_136 c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by linarith)
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap F K').injective
  have h_step_23385 : AuxNs4315 (G g) B₁ := of_mvpoly_poly_lem_100 _ h_step_16121
  have h_step_39736 : ∀ l, AuxNs4315 (G g) (A₁ l) := fun l => of_mvpoly_poly_lem_100 _ (h_step_51502 l)
  by_cases h_step_37778 : mvpolyPolyEvalDef_14 c'' t ϑ B₁ = 0
  · exact Or.inl (hrel B₁ (of_mvpoly_poly_lem_7 h_step_23385 (by omega)) h_step_20115 h_step_37778)
  by_cases h_step_52757 : mvpolyPolyEvalDef_14 c'' t ϑ (Polynomial.derivative W₁) = 0
  · exact Or.inl (hrel _ (poly_of_mvpoly_lem h_step_14102) (aux_ne_zero_lem_14 _ _ _ h_step_13218 h_step_55805 h_step_39457) h_step_52757)
  right
  have h_step_40667 : AuxNs1544.aux_sym_271 ⟨W₁, B₁, A₁, h_step_13218⟩ c'' t ϑ = x :=
    funext fun l => by rw [AuxNs1544.aux_sym_271, ← h_step_24503 l, mul_div_cancel_left₀ _ h_step_37778]
  have h_step_46986 : ∀ i, aux_sym_388 g (ρ i) := fun i => of_mvpoly_lem_107 Sum.inr_injective (hρ i ▸ hsize.2.2 i)
  have hreg : AuxNs1544.AuxNs315 ⟨W₁, B₁, A₁, h_step_13218⟩ c'' t ϑ := ⟨h_step_168, h_step_52757, fun l => by rw [h_step_40667]; exact h_step_31185.ne_zero l⟩
  have h_step_55826 : ∀ i, aeval x' (ρ i) = 0 := fun i => by
    have := aux_sym_6647 (.inr i) (by simp [hT, aux_decl_202])
    simpa [aux_sym_2690, hρ i, aeval_rename] using this
  have h1 : G g ≤ G^[3] g := aux_lem_192 hG g (i := 1) (j := 3) (by norm_num)
  have h_step_23948 : AuxNs1544.AuxNs32 ⟨W₁, B₁, A₁, h_step_13218⟩ ρ (G^[3] g) :=
    ⟨h_step_92, of_mvpoly_poly_lem_7 h_step_14102 (by omega), of_mvpoly_poly_lem_7 h_step_23385 h1, fun l => of_mvpoly_poly_lem_7 (h_step_39736 l) h1,
      fun i => AuxNs3435.aux_sym_6714 (by omega) (h_step_46986 i)⟩
  have h3 : G^[3] g ≤ G' g := (aux_lem_192 hG g (by norm_num)).trans h_step_256
  have h5 : G^[5] g ≤ G' g := (aux_lem_192 hG g (by norm_num)).trans h_step_256
  refine ⟨γ' ⊕ δ, inferInstance, ⟨W₁, B₁, A₁, h_step_13218⟩, c'', ϑ, aux_sym_7553 h_step_23948 h3, fun k => (h_step_39626 k).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h5) (by linarith)),
    hV F (γ' ⊕ δ) σ K' 𝓛.s r ⟨W₁, B₁, A₁, h_step_13218⟩ ρ c'' 𝓛.e x' h_step_43419 h_step_33993 h_step_39457 h_step_55805 h_step_20115 h_step_8233 h_step_55826, hreg, h_step_40667,
    ⟨θ₁, 1, AuxNs3435.aux_sym_6714 (h1.trans h3) (AuxNs3435.aux_sym_10023 hθ _),
      ⟨by simp, by simp; exact Nat.one_le_two_pow⟩, by simp, by simp [ϑ, aux_sym_636, aeval_def]⟩, ?_, ?_⟩
  ·
    refine hS F σ r 𝓛 c₀ x V A (γ' ⊕ δ) ⟨W₁, B₁, A₁, h_step_13218⟩ c'' (Sum.inl ∘ j) ϑ h_step_51578.1 h_step_31185 hreg h_step_40667 ?_
    intro S _ _ t' θ' h_step_15602 h_step_53770
    let A₂ : (γ' ⊕ δ) ⊕ (σ ⊕ Fin r) → Polynomial (MvPolynomial ((γ' ⊕ δ) ⊕ Fin 𝓛.s) ℤ) :=
      Sum.elim (fun k => B₁ * Polynomial.C (X (.inl k))) A₁
    have h_step_51812 : (fun l => mvpolyPolyEvalDef_14 (algebraMap F K' ∘ c'') (x' ∘ aux_decl_202 𝓛) h_step_43419 (A₂ l) /
        mvpolyPolyEvalDef_14 (algebraMap F K' ∘ c'') (x' ∘ aux_decl_202 𝓛) h_step_43419 B₁) = Sum.elim (algebraMap F K' ∘ c'') x' := by
      funext l
      rcases l with k | l
      · simp only [A₂, Sum.elim_inl, mvpolyPolyEvalDef_14, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h_step_20115 ⊢
        rw [mul_div_cancel_left₀ _ h_step_20115]; simp [aux_sym_636]
      · simp only [A₂, Sum.elim_inr]; rw [← h_step_8233 l, mul_div_cancel_left₀ _ h_step_20115]
    have h_step_3218 : (fun l => mvpolyPolyEvalDef_14 (algebraMap F S ∘ c'') t' θ' (A₂ l) *
        Ring.inverse (mvpolyPolyEvalDef_14 (algebraMap F S ∘ c'') t' θ' B₁)) = Sum.elim (algebraMap F S ∘ c'')
          (fun l => mvpolyPolyEvalDef_14 (algebraMap F S ∘ c'') t' θ' (A₁ l) *
            Ring.inverse (mvpolyPolyEvalDef_14 (algebraMap F S ∘ c'') t' θ' B₁)) := by
      funext l
      rcases l with k | l
      · have aux_sym_6589 := Ring.mul_inverse_cancel _ h_step_53770
        simp only [A₂, Sum.elim_inl, mvpolyPolyEvalDef_14, Polynomial.eval₂_mul, Polynomial.eval₂_C] at aux_sym_6589 ⊢
        rw [mul_comm (Polynomial.eval₂ _ _ B₁), mul_assoc, aux_sym_6589, mul_one]; simp [aux_sym_636]
      · rfl
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ Set.range (aux_decl_202 𝓛)
      · exact Or.inr hi
      left
      have h_step_53039 : i ∉ T := by
        rw [hT, Finset.mem_map]; rintro ⟨b, -, hb'⟩; exact hi ⟨b, hb'⟩
      have aux_sym_706 : aeval (Sum.elim (algebraMap F K' ∘ c'') x') (rename (Sum.map (Sum.inl ∘ j) id) (aux_sym_2690 𝓛 i)) = 0 := by
        rw [aeval_rename]
        have heq : Sum.elim (algebraMap F K' ∘ c'') x' ∘ Sum.map (Sum.inl ∘ j) id =
            Sum.elim (algebraMap F K' ∘ c₀) x' := by
          funext l; rcases l with k | l
          · simp [c'', ← h_step_51578.1]
          · rfl
        rw [heq]; exact aux_sym_6647 i h_step_53039
      have hgen : mvpolyPolyEvalDef_14 (algebraMap F K' ∘ c'') (x' ∘ aux_decl_202 𝓛) h_step_43419
          (aux_decl_544 B₁ A₂ (rename (Sum.map (Sum.inl ∘ j) id) (aux_sym_2690 𝓛 i))) = 0 := by
        rw [mvpoly_aeval_lem_29 _ _ _ _ _ _ h_step_20115, h_step_51812, aux_sym_706, mul_zero]
      have h := h_step_8321 F (γ' ⊕ δ) (Fin 𝓛.s) K' S c'' (x' ∘ aux_decl_202 𝓛) h_step_43419 W₁ _ h_step_33993 h_step_13218 h_step_39457 h_step_55805 hgen t' θ' h_step_15602
      rw [mvpoly_aeval_eq_of_poly_lem_7 _ _ _ _ _ _ h_step_53770, h_step_3218] at h
      exact (h_step_53770.pow _).mul_right_eq_zero.1 h
    · have hgen : mvpolyPolyEvalDef_14 (algebraMap F K' ∘ c'') (x' ∘ aux_decl_202 𝓛) h_step_43419
          (A₁ (aux_decl_202 𝓛 i) - B₁ * Polynomial.C (X (.inr i))) = 0 := by
        have := h_step_8233 (aux_decl_202 𝓛 i)
        simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at this ⊢
        rw [← this]; simp [aux_sym_636]
      have h := h_step_8321 F (γ' ⊕ δ) (Fin 𝓛.s) K' S c'' (x' ∘ aux_decl_202 𝓛) h_step_43419 W₁ _ h_step_33993 h_step_13218 h_step_39457 h_step_55805 hgen t' θ' h_step_15602
      simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
      have aux_sym_6589 := Ring.mul_inverse_cancel _ h_step_53770
      simp only [mvpolyPolyEvalDef_14] at aux_sym_6589 ⊢
      rw [sub_eq_zero.1 h, mul_right_comm, aux_sym_6589, one_mul]
      simp [aux_sym_636]
  ·
    intro E _ _ z t₀ h_step_41793 h hz h_step_5172 h_step_37728
    have h_step_14371 : 1 ≤ (G^[5] g : ℝ) * aux_decl_136 c₀ := by
      have : (1 : ℝ) ≤ G^[5] g := by exact_mod_cast h_step_33630.trans (aux_lem_192 hG g (i := 1) (j := 5) (by norm_num))
      nlinarith
    rcases h_step_40680 h_step_8321 a G hG (h_step_11688 h_step_8321 a G hG hInv h_step_26224) F (γ' ⊕ δ) σ 𝓛.s r (G^[3] g) ⟨W₁, B₁, A₁, h_step_13218⟩ ρ c'' t ϑ
        (G^[5] g * aux_decl_136 c₀) K' (x' ∘ aux_decl_202 𝓛) h_step_43419 ha h_step_23948 h_step_14371 h_step_39626 hreg h_step_33993 h_step_55805 aux_sym_3171 E z t₀ h_step_41793 h hz h_step_5172
        h_step_37728 with hR | hR
    · left
      have h7 : G^[4] (G^[3] g) = G^[7] g := (Function.iterate_add_apply G 4 3 g).symm
      have h_step_28065 : G^[7] g * G^[5] g ≤ G^[8] g := aux_le_lem_5201 hG g (by norm_num) (by norm_num)
      have h_step_163 : G^[8] g ≤ G^[9] g := aux_lem_192 hG g (by norm_num)
      refine aux_lem_22205 hR (by rw [h7]; omega) ?_
      rw [h7]
      have h_step_45198 : (1 : ℝ) ≤ G^[5] g := by exact_mod_cast h_step_33630.trans (aux_lem_192 hG g (i := 1) (j := 5) (by norm_num))
      have h_step_53946 : ((G^[7] g : ℕ) : ℝ) * G^[5] g ≤ G' g := by exact_mod_cast h_step_28065.trans (h_step_163.trans h_step_256)
      exact aux_le_lem_5481 (Nat.cast_nonneg _) h_step_45198 h_step_53946 h_step_13691 (abs_nonneg h)
    · exact Or.inr hR

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
