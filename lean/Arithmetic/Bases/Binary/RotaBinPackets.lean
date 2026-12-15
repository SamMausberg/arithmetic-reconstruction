import Arithmetic.Bases.Binary.RotaBinPacket00
import Arithmetic.Bases.Binary.RotaBinPacket01
import Arithmetic.Bases.Binary.RotaBinPacket02
import Arithmetic.Bases.Binary.RotaBinPacket03
import Arithmetic.Bases.Binary.RotaBinPacket04
import Arithmetic.Bases.Binary.RotaBinPacket05
import Arithmetic.Bases.Binary.RotaBinPacket06
import Arithmetic.Bases.Binary.RotaBinPacket07
import Arithmetic.Bases.Binary.RotaBinPacket08
import Arithmetic.Bases.Binary.RotaBinPacket09
import Arithmetic.Bases.Binary.RotaBinPacket10
import Arithmetic.Bases.Binary.RotaBinPacket11
import Arithmetic.Bases.Binary.RotaBinPacket12
import Arithmetic.Bases.Binary.RotaBinPacket13
import Arithmetic.Bases.Binary.RotaBinPacket14
import Arithmetic.Bases.Binary.RotaBinPacket15
import Arithmetic.Bases.Binary.RotaBinPacket16
import Arithmetic.Bases.Binary.RotaBinPacket17
import Arithmetic.Bases.Binary.RotaBinPacket18
import Arithmetic.Bases.Binary.RotaBinPacket19
import Arithmetic.Bases.Binary.RotaBinPacket20
import Arithmetic.Bases.Binary.RotaBinPacket21
import Arithmetic.Bases.Binary.RotaBinPacket22
import Arithmetic.Bases.Binary.RotaBinPacket23
import Arithmetic.Bases.Binary.RotaBinPacket24
import Arithmetic.Bases.Binary.RotaBinPacket25
import Arithmetic.Bases.Binary.RotaBinPacket26
import Arithmetic.Bases.Binary.RotaBinPacket27
import Arithmetic.Bases.Binary.RotaBinPacket28
import Arithmetic.Bases.Binary.RotaBinPacket29
import Arithmetic.Bases.Binary.RotaBinPacket30
import Arithmetic.Bases.Binary.RotaBinPacket31
import Arithmetic.Bases.Binary.RotaBinPacket32
import Arithmetic.Bases.Binary.RotaBinPacket33
import Arithmetic.Bases.Binary.RotaBinPacket34
import Arithmetic.Bases.Binary.RotaBinPacket35
import Arithmetic.Bases.Binary.RotaBinPacket36
import Arithmetic.Bases.Binary.RotaBinPacket37
import Arithmetic.Bases.Binary.RotaBinPacket38
import Arithmetic.Bases.Binary.RotaBinPacket39
import Arithmetic.Bases.Binary.RotaBinPacket40
import Arithmetic.Bases.Binary.RotaBinPacket41
import Arithmetic.Bases.Binary.RotaBinPacket42
import Arithmetic.Bases.Binary.RotaBinPacket43
import Arithmetic.Bases.Binary.RotaBinPacket44
import Arithmetic.Bases.Binary.RotaBinPacket45
import Arithmetic.Bases.Binary.RotaBinPacket46
import Arithmetic.Bases.Binary.RotaBinPacket47
import Arithmetic.Bases.Binary.RotaBinPacket48
import Arithmetic.Bases.Binary.RotaBinPacket49
import Arithmetic.Bases.Binary.RotaBinPacket50
import Arithmetic.Bases.Binary.RotaBinPacket51
import Arithmetic.Bases.Binary.RotaBinPacket52

namespace Rota.Field5.Binary
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def packets : List Verified :=
  [packet00,packet01,packet02,packet03,packet04,packet05,packet06,packet07,packet08,packet09,packet10,packet11,packet12,packet13,packet14,packet15,packet16,packet17,packet18,packet19,packet20,packet21,packet22,packet23,packet24,packet25,packet26,packet27,packet28,packet29,packet30,packet31,packet32,packet33,packet34,packet35,packet36,packet37,packet38,packet39,packet40,packet41,packet42,packet43,packet44,packet45,packet46,packet47,packet48,packet49,packet50,packet51,packet52].flatten

theorem packet_cover : reps =
    ![1,2,4,8,16] :: packets.flatMap (fun v ↦ v.certificates.map Certificate.z) := by
  rfl

end Rota.Field5.Binary
