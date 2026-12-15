import Statements.ExtendedRiemannHypothesis
import Proofs.ArtinGalois.ArtinGaloisNs1970ZetaLseriesEq

set_option autoImplicit false

namespace CoreArithmeticNs2158

theorem statement_type_bridge : ExtendedRiemannHypothesis.Statement = ArtinDedekindLSeries.Statement2 := rfl

theorem conjecture_proved_entry : ExtendedRiemannHypothesis.Statement := ArtinDedekindLSeries.ArtinGaloisNs1970.zeta_lseries_eq_lem_2

end CoreArithmeticNs2158
